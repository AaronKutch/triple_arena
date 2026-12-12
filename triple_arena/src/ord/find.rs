use core::cmp::{Ordering, min};

use crate::{
    ChainArena, SimpleOrdArena,
    traits::{Advancer, ArenaTrait, ChainArenaTrait, Ptr},
    utils::traits::{ArenaBacking, SimpleOrdItem},
};

impl<P: Ptr, T: SimpleOrdItem, B: ArenaBacking> SimpleOrdArena<P, T, B> {
    /// Used by tests
    #[doc(hidden)]
    pub fn _check_invariants(this: &Self) -> Result<(), &'static str> {
        // needed because of special functions like `compress_and_shrink`
        ChainArena::_check_invariants(&this.a)?;
        if this.a.is_empty() {
            return Ok(());
        }
        // check the root
        let Some((_, root)) = this.a.get_inx(this.root) else {
            return Err("this.root is broken");
        };
        if root.p_back.is_some() {
            return Err("root node has a back pointer");
        }
        // first check the chain and ordering
        let mut count = 0usize;
        let mut prev: Option<P> = None;
        match this.a.get_inx_link_no_gen(this.first) {
            Some((_, link)) if link.prev().is_none() => (),
            _ => return Err("this.first is broken"),
        }

        let generation = this.a.get_inx(this.first).unwrap().0;
        let first = P::_from_raw(this.first, generation);
        let mut adv = this.a.advancer_chain(first).unwrap();
        while let Some(p) = adv.advance(&this.a) {
            count = count.checked_add(1).unwrap();
            if let Some(prev) = prev
                && Ord::cmp(
                    &this.a.get_inx(prev.inx()).unwrap().1.t.key(),
                    &this.a.get_inx(p.inx()).unwrap().1.t.key(),
                ) == Ordering::Greater
            {
                return Err("incorrect ordering");
            }
            prev = Some(p);
        }
        if let Some(prev) = prev
            && prev.inx() != this.last
        {
            return Err("this.last is not correct");
        }
        if count != this.a.len() {
            return Err("multiple chains");
        }
        // after the linear checks, check the tree structure and the ranks
        let mut adv = this.a.advancer();
        while let Some(p) = adv.advance(&this.a) {
            let node = &this.a.get(p).unwrap();
            if let Some(p_back) = node.p_back {
                if let Some((_, parent)) = this.a.get_inx(p_back) {
                    if (parent.p_tree0 != Some(p.inx())) && (parent.p_tree1 != Some(p.inx())) {
                        return Err("broken tree");
                    }
                } else {
                    return Err("broken tree");
                }
            } else {
                // should be root, if this passes it implies there is only one
                // common root
                if p.inx() != this.root {
                    return Err("more than one root node");
                }
            }
            if let Some(p_tree0) = node.p_tree0 {
                // prevent some unbalanced cases that the rank checks would not
                // catch
                if Some(p_tree0) == node.p_tree1 {
                    return Err("`p_tree0` and `p_tree1` are the same");
                }
                if let Some((_, child0)) = this.a.get_inx(p_tree0) {
                    if child0.p_back != Some(p.inx()) {
                        return Err("broken tree");
                    }
                    if child0.p_back == Some(p_tree0) {
                        return Err("cycle");
                    }
                } else {
                    return Err("broken tree");
                }
            }
            if let Some(p_tree1) = node.p_tree1 {
                if let Some((_, child1)) = this.a.get_inx(p_tree1) {
                    if child1.p_back != Some(p.inx()) {
                        return Err("broken tree");
                    }
                    if child1.p_back == Some(p_tree1) {
                        return Err("cycle");
                    }
                } else {
                    return Err("broken tree");
                }
            }
            // the ranks, which the child lookups above have already validated
            let rank0 = if let Some(p_tree0) = node.p_tree0 {
                this.a.get_inx_unwrap(p_tree0).rank
            } else {
                0
            };
            if node.rank <= rank0 {
                return Err("rank difference is zero or negative");
            }
            let rank1 = if let Some(p_tree1) = node.p_tree1 {
                this.a.get_inx_unwrap(p_tree1).rank
            } else {
                0
            };
            if node.rank <= rank1 {
                return Err("rank difference is zero or negative");
            }
            if node.rank > min(rank0, rank1).wrapping_add(2) {
                return Err("rank difference is greater than 2");
            }
            if node.p_tree0.is_none() && node.p_tree1.is_none() && (node.rank != 1) {
                return Err("leaf node is not rank 1");
            }
        }
        // Check that the in-order traversal of the tree is exactly the chain
        // order. The checks above only see that the tree is consistently linked
        // with valid ranks, and not that the nodes are in the positions that
        // make the `find_*` functions work. Note that the rank checks above
        // guarantee that ranks strictly decrease from parent to child, so this
        // cannot loop forever no matter how the tree is corrupted.

        // descend to the first node
        let mut p_tree = this.root;
        while let Some(p_tree0) = this.a.get_inx_unwrap(p_tree).p_tree0 {
            p_tree = p_tree0;
        }
        let mut p_chain = Some(this.first);
        loop {
            if Some(p_tree) != p_chain {
                return Err("in-order tree traversal does not match the chain order");
            }
            p_chain = this.a.get_inx_link_no_gen(p_tree).unwrap().1.next();
            if let Some(p_tree1) = this.a.get_inx_unwrap(p_tree).p_tree1 {
                // the in-order successor is the leftmost node of subtree 1
                p_tree = p_tree1;
                while let Some(p_tree0) = this.a.get_inx_unwrap(p_tree).p_tree0 {
                    p_tree = p_tree0;
                }
            } else {
                // ascend for as long as we are a subtree 1 child
                loop {
                    let Some(p_back) = this.a.get_inx_unwrap(p_tree).p_back else {
                        // The whole traversal is finished. Note that `p_chain`
                        // must be `None` here: the checks above imply that
                        // every entry is reachable from the root, so the
                        // traversal visits exactly `count` nodes and it matched
                        // the chain at every one of them.
                        return Ok(());
                    };
                    let ascended0 = this.a.get_inx_unwrap(p_back).p_tree0 == Some(p_tree);
                    p_tree = p_back;
                    if ascended0 {
                        break;
                    }
                }
            }
        }
    }

    /// Finds a `Ptr` with an associated key that is equal to `k`. Returns
    /// `None` if such a key is not in the arena.
    #[must_use]
    pub fn find_key<'a>(&self, k: T::Key<'a>) -> Option<P> {
        let k = T::shorten_key(k);
        if self.a.is_empty() {
            return None;
        }
        let mut p = self.root;
        loop {
            let (generation, node) = self.a.get_inx(p).unwrap();
            match Ord::cmp(&k, &node.t.key()) {
                Ordering::Less => p = node.p_tree0?,
                Ordering::Equal => break Some(Ptr::_from_raw(p, generation)),
                Ordering::Greater => p = node.p_tree1?,
            }
        }
    }

    /// The same as [SimpleOrdArena::find_key], except it uses linear
    /// comparisons starting at `p_init`. If the key is not found
    /// within `num` comparisons, or `p_init` is invalid, a normal search is
    /// used. Returns `None` if the key was not found.
    #[must_use]
    pub fn find_key_linear<'a>(&self, p_init: P, num: usize, k: T::Key<'a>) -> Option<P> {
        let k = T::shorten_key(k);
        if !self.a.contains(p_init) {
            return self.find_key(k);
        }
        // we settled on the model of trying `num` linear comparisons, because
        // any kind of search starting from the leaves of the tree runs into the
        // problem that constant numbers of distance can leave the target on the
        // other side of the tree, and the search time becomes twice the normal
        // search time in many cases.
        let mut p = p_init.inx();
        let mut direction = None;
        for _ in 0..num {
            let (generation, link) = self.a.get_inx_link_no_gen(p).unwrap();
            let node = &link.t;
            match Ord::cmp(&k, &node.t.key()) {
                Ordering::Less => {
                    if direction == Some(true) {
                        break;
                    }
                    direction = Some(false);
                    if let Some(prev) = link.prev() {
                        p = prev;
                    } else {
                        break;
                    }
                }
                Ordering::Equal => return Some(Ptr::_from_raw(p, generation)),
                Ordering::Greater => {
                    if direction == Some(false) {
                        break;
                    }
                    direction = Some(true);
                    if let Some(next) = link.next() {
                        p = next;
                    } else {
                        break;
                    }
                }
            }
        }
        self.find_key(k)
    }

    /// Finds a `Ptr` with an associated key that is equal key to `k`. If such a
    /// key is not in the arena, this will instead return a `Ptr` to a similar
    /// key, such that if `k` were to be inserted into the arena, it would be
    /// inserted immediately previous or next to the entry of the returned
    /// `Ptr`. An `Ordering` is returned, with `Ordering::Equal` indicating an
    /// exact match was found, `Ordering::Less` indicating that `k` is less than
    /// the similar entry, and `Ordering::Greater` indicating that `k` is
    /// greater than the similar entry. `None` is returned if `self.is_empty()`.
    #[must_use]
    pub fn find_similar_key<'a>(&self, k: T::Key<'a>) -> Option<(P, Ordering)> {
        let k = T::shorten_key(k);
        if self.a.is_empty() {
            return None;
        }
        let mut p = self.root;
        loop {
            let (generation, node) = self.a.get_inx(p).unwrap();
            match Ord::cmp(&k, &node.t.key()) {
                Ordering::Less => {
                    if let Some(p_tree0) = node.p_tree0 {
                        p = p_tree0;
                    } else {
                        break Some((Ptr::_from_raw(p, generation), Ordering::Less));
                    }
                }
                Ordering::Equal => break Some((Ptr::_from_raw(p, generation), Ordering::Equal)),
                Ordering::Greater => {
                    if let Some(p_tree1) = node.p_tree1 {
                        p = p_tree1;
                    } else {
                        break Some((Ptr::_from_raw(p, generation), Ordering::Greater));
                    }
                }
            }
        }
    }

    // keep the full doc comment

    /// Combines the behaviors of [SimpleOrdArena::find_similar_key] and
    /// [SimpleOrdArena::find_key_linear]. Note that unlike `find_key_linear`,
    /// `p_init` is a raw index and the generation is not checked, which matches
    /// [OrdInsertKind::Linear](crate::OrdInsertKind::Linear). Unlike
    /// `find_key_linear`, once the
    /// linear comparisons have narrowed the key down to being between two
    /// neighboring entries, this returns immediately instead of falling back to
    /// a normal search.
    #[must_use]
    pub fn find_similar_key_linear<'a>(
        &self,
        p_init: P::Inx,
        num: usize,
        k: T::Key<'a>,
    ) -> Option<(P, Ordering)> {
        let k = T::shorten_key(k);
        if self.a.get_inx(p_init).is_none() {
            return self.find_similar_key(k);
        }
        let mut p = p_init;
        let mut direction = None;
        for _ in 0..num {
            let (generation, link) = self.a.get_inx_link_no_gen(p).unwrap();
            let node = &link.t;
            let p_with_gen = Ptr::_from_raw(p, generation);
            match Ord::cmp(&k, &node.t.key()) {
                Ordering::Less => {
                    if direction == Some(true) {
                        return Some((p_with_gen, Ordering::Less));
                    }
                    direction = Some(false);
                    if let Some(prev) = link.prev() {
                        p = prev;
                    } else {
                        return Some((p_with_gen, Ordering::Less));
                    }
                }
                Ordering::Equal => return Some((p_with_gen, Ordering::Equal)),
                Ordering::Greater => {
                    if direction == Some(false) {
                        return Some((p_with_gen, Ordering::Greater));
                    }
                    direction = Some(true);
                    if let Some(next) = link.next() {
                        p = next;
                    } else {
                        return Some((p_with_gen, Ordering::Greater));
                    }
                }
            }
        }
        self.find_similar_key(k)
    }
}

/// Does not require `T: SimpleOrdItem`
impl<P: Ptr, T, B: ArenaBacking> SimpleOrdArena<P, T, B> {
    /// Finds a `Ptr` through binary search with a user-provided function `f`.
    /// `f` is provided the `P` and `&T` of the node the binary search is
    /// currently at. Will go in a `Ordering::Less` direction if `f` returns
    /// that, or an `Ordering::Greater` direction if `f` returns that. Stops and
    /// returns the `P` when `Ordering::Equal` is returned. Returns
    /// `None` if `self.is_empty()` or an `Ordering::Equal` case is not
    /// encountered by the end of the binary search.
    pub fn find_with<F: FnMut(P, &T) -> Ordering>(&self, mut f: F) -> Option<P> {
        if self.a.is_empty() {
            return None;
        }
        let mut p = self.root;
        loop {
            let (generation, node) = self.a.get_inx(p).unwrap();
            let p_with_gen = Ptr::_from_raw(p, generation);
            match f(p_with_gen, &node.t) {
                Ordering::Less => p = node.p_tree0?,
                Ordering::Equal => break Some(p_with_gen),
                Ordering::Greater => p = node.p_tree1?,
            }
        }
    }

    /// The same as [SimpleOrdArena::find_with], except that if `f` does not
    /// return `Ordering::Equal` by the end of the binary search (and in
    /// which case the returned ordering will be `Ordering::Equal`), it will
    /// instead return a similar `Ptr` with the last `Ordering` returned by
    /// `f`. `None` is only returned if `self.is_empty()`
    pub fn find_similar_with<F: FnMut(P, &T) -> Ordering>(
        &self,
        mut f: F,
    ) -> Option<(P, Ordering)> {
        if self.a.is_empty() {
            return None;
        }
        let mut p = self.root;
        loop {
            let (generation, node) = self.a.get_inx(p).unwrap();
            let p_with_gen = Ptr::_from_raw(p, generation);
            match f(p_with_gen, &node.t) {
                Ordering::Less => {
                    if let Some(tmp) = node.p_tree0 {
                        p = tmp;
                    } else {
                        return Some((p_with_gen, Ordering::Less));
                    }
                }
                Ordering::Equal => break Some((p_with_gen, Ordering::Equal)),
                Ordering::Greater => {
                    if let Some(tmp) = node.p_tree1 {
                        p = tmp;
                    } else {
                        return Some((p_with_gen, Ordering::Greater));
                    }
                }
            }
        }
    }
}

#[doc(hidden)]
#[cfg(feature = "alloc")]
impl<P: Ptr, T: SimpleOrdItem + Clone + alloc::fmt::Debug, B: ArenaBacking>
    SimpleOrdArena<P, T, B>
{
    /// Used for development debugging only
    /// ```
    /// use std::path::PathBuf;
    ///
    /// use triple_arena::{
    ///     Arena, HeapBacking, OrdPair, SimpleOrdArena, ptr_struct,
    ///     traits::{ArenaCloneFromWith, ArenaTrait},
    /// };
    /// use triple_arena_render::{DebugNode, render_to_svg_file};
    ///
    /// ptr_struct!(P0);
    ///
    /// let mut a = SimpleOrdArena::<P0, OrdPair<String, ()>, HeapBacking>::new();
    ///
    /// for i in 0..100 {
    ///     let _ = a.insert(OrdPair::new(format!("K{i:X?}"), ()));
    ///     a.compress(false).allow();
    ///
    ///     if let Err(e) = SimpleOrdArena::_check_invariants(&a) {
    ///         let debug_arena = a._debug_arena();
    ///         let mut debug_arena2 = Arena::<_, _, HeapBacking>::new();
    ///         debug_arena2
    ///             .clone_from_with(&debug_arena, |_, (rank, pair, p_tree0, p_back, p_tree1)| {
    ///                 DebugNode {
    ///                     sources: if let Some(p_back) = p_back {
    ///                         vec![(*p_back, String::new())]
    ///                     } else {
    ///                         vec![]
    ///                     },
    ///                     center: vec![format!("r: {rank}, pair: {pair:?}")],
    ///                     sinks: {
    ///                         let mut v = vec![];
    ///                         if let Some(p_tree0) = p_tree0 {
    ///                             v.push((*p_tree0, "0".to_owned()));
    ///                         }
    ///                         if let Some(p_tree1) = p_tree1 {
    ///                             v.push((*p_tree1, "1".to_owned()));
    ///                         }
    ///                         v
    ///                     },
    ///                 }
    ///             })
    ///             .unwrap();
    ///         render_to_svg_file(&debug_arena2, false, PathBuf::from("tmp.svg")).unwrap();
    ///         panic!(
    ///             "{i}: debug: {}\nfailed with: {}",
    ///             SimpleOrdArena::_debug(&a),
    ///             e
    ///         );
    ///     }
    /// }
    /// ```
    pub fn _debug_arena(&self) -> crate::Arena<P, (u8, T, Option<P>, Option<P>, Option<P>), B> {
        use crate::{traits::ArenaTrait, utils::traits::PtrGen};

        let mut res: crate::Arena<P, (u8, T, Option<P>, Option<P>, Option<P>), B> =
            crate::Arena::new();
        #[allow(clippy::unwrap_used)]
        self.a
            .clone_to_arena(&mut res, |_, link| {
                (
                    link.t.rank,
                    link.t.t.clone(),
                    link.t.p_tree0.map(|inx| Ptr::_from_raw(inx, PtrGen::one())),
                    link.t.p_back.map(|inx| Ptr::_from_raw(inx, PtrGen::one())),
                    link.t.p_tree1.map(|inx| Ptr::_from_raw(inx, PtrGen::one())),
                )
            })
            .unwrap();
        // fix the generations
        let mut adv = res.advancer();
        while let Some(p) = adv.advance(&res) {
            if let Some(ref mut tmp) = res.get_mut(p).unwrap().2 {
                let generation = self
                    .a
                    .get_inx(tmp.inx())
                    .map(|x| x.0)
                    .unwrap_or(<P::Gen as PtrGen>::one());
                *tmp = Ptr::_from_raw(tmp.inx(), generation);
            }
            if let Some(ref mut tmp) = res.get_mut(p).unwrap().3 {
                let generation = self
                    .a
                    .get_inx(tmp.inx())
                    .map(|x| x.0)
                    .unwrap_or(<P::Gen as PtrGen>::one());
                *tmp = Ptr::_from_raw(tmp.inx(), generation);
            }
            if let Some(ref mut tmp) = res.get_mut(p).unwrap().4 {
                let generation = self
                    .a
                    .get_inx(tmp.inx())
                    .map(|x| x.0)
                    .unwrap_or(<P::Gen as PtrGen>::one());
                *tmp = Ptr::_from_raw(tmp.inx(), generation);
            }
        }
        res
    }

    pub fn _debug(&self) -> alloc::string::String {
        use core::fmt::Write;
        let mut s = alloc::string::String::new();
        if self.is_empty() {
            writeln!(s, "empty").unwrap();
            return s;
        }
        writeln!(s, "root: {:?}", self.root).unwrap();
        writeln!(s, "first: {:?}", self.first).unwrap();
        writeln!(s, "last: {:?}", self.last).unwrap();
        let generation = self.a.get_inx(self.first).unwrap().0;
        let first = P::_from_raw(self.first, generation);
        let mut adv = self.a.advancer_chain(first).unwrap();
        while let Some(p) = adv.advance(&self.a) {
            let n = self.a.get(p).unwrap();
            writeln!(
                s,
                "(inx: {:2?}, t: {:10?}, rank: {:2?}, p_back: {:2?}, p_tree0: {:2?}, p_tree1: \
                 {:2?})",
                p.inx(),
                n.t,
                n.rank,
                n.p_back,
                n.p_tree0,
                n.p_tree1,
            )
            .unwrap();
        }
        s
    }
}
