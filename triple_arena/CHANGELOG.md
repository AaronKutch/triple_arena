# Changelog

## [0.15.2] - 2026-12-11
### Fixes
- Fixed the `O(n^2)` expense in `SurjectArena::compress_with`. This is technically a breaking change but only to the `SurjectShared` utility struct.

## [0.15.1] - 2026-08-26
This is just to guarantee `recasting` 0.2.3

## [0.15.0] - 2026-08-26
### Crate
- MSRV 1.88

### Changes
- All the Arenas have a new `B: ArenaBacking` third generic parameter that is defaulted with the "alloc" feature, so that existing uses use the same unlimited heap backing that they did before. Added stack backing (for which `const` support could be added in the future), limited heap backing, and fixed heap backing standard options.
- Added new traits with new methods and put all traits under modules, they can be glob imported in some cases to preserve ease of use.
- Added new `DirectArena` type.
- Unified `ChainNoGenArena` and `ChainArena` so that there is just one `ChainArena` type now, optimized for space, since usually if the neighboring generation counters are needed, then you are probably accessing their cache lines anyways. The generation counters on interlinks are often not needed.
- Removed the old `OrdArena`, added a `SimpleOrdArena` which is almost the same as the old `OrdArena` except that it allows getting the key from a substructure of a single `T`. `SimpleOrdArena` will be preserved as an ideal ordered arena into the future. A full `OrdArena<P, K, V, B>` arena with optimized cache locality will be added in a future version. `SimpleOrdArena<P, OrdPair<K, V>, B>` can be used to replicate the old `OrdArena`.
- Reworked `SurjectArena` around "element" and "shared value" terminology instead of "key" and "value", and renamed a bunch of stuff
- `SurjectArena` now implements `ArenaTrait`, `DisjointableArenaTrait`, and `CompactArenaTrait`, which is what supplies its `new`, `with_min_capacity`, `capacity`, `len`, `is_empty`, `contains`, `get*`, `get_disjoint*`, `invalidate`, `remove`, `clear`, `compress*`, and iteration functions. The element side is what all of these act on, and `with_min_capacity_separated` is available if the two internal capacities need to differ. Note that `ArenaTrait::compress_with` for `SurjectArena`s is the only element-wise method in the crate with `O(n^2)` complexity, because the relative ordering it has to preserve leaves the surjects scattered.
- Added `SurjectArena::compress_canonical` and `SurjectArena::transfer_canonical_reallocating`, which are `O(n)` and lay the elements of a surject out contiguously for cache locality. Also added `drain_surject`, `drain_combined`, `iter_surject`, `iter_combined`, `advancer_surject`, and entry based insertion.
- Be aware that the advancers and iterators that come with `ArenaTrait` are not ordered like they were previously for the ordered arena type. The `*_ordered` versions should be used instead if needed.
- More ideal deterministic behavior, it should be stable for the foreseeable future (but note however that the heap types can have nondeterminism in some capacity interactive cases from the allocator giving extra). For duplicating `Ptr` validities across arenas however, we recommend the new `ArenaDirectInsertTrait` and arenas that implement it to follow `ArenaInsertTrait` type arenas.
- Generation overflow no longer panics, has the best possible behavior in the default case, and can be explicitly checked with various functions now.
- The `PtrInx` and `PtrGen` traits have been changed to be safe, and have stricter semantics around conversion now
- Removed `swap`, `replace_and_update_gen`, and `replace_and_keep_gen` because they were barely used, would have very awkward signatures with the new design, and wouldn't work with potential future `!Overwrite` abilities
- Removed a bunch of `try_insert`, `insert_with`, etc functions in favor of entry methods that are more general
- `Collection` is now a trait parameter on `Advancer`
- Added a required `Advancer::empty` method
- The `Advancer` trait now specifies that implementations should always fuse
- The `Ptr` traits now have `Sized + 'static` bounds, they should never have lifetimes due to their entire purposes, and I don't know of any use for `dyn Ptr`.
- Removed `compress_and_shrink*` in favor of just `compress*` functions, `self.reallocate_min_capacity(self.len())` can be used afterwards to retain the original functionality
- Removed the `remove_by`, `capacity_drain`, and `*_shrink` functions. With some backings, shrinking capacity is not actually possible. The `reallocate_min_capacity` method should be used in tandem with other functions instead.
- Added `set_generation`, `inc_generation`, `find_first_ptr`, `find_last_inx_ptr`, and other low level manipulation functions
- Removed direct serialization on the arenas (but kept serialization of `PtrInx`, `PtrGen`, `Ptr`, and some other types like `Link`s). Directly serializing the arenas was almost always a bad idea for explosive capacity reasons, and almost always should have a manual implementation customized for the particular purpose. See the revised `serde_docs` for more.
- Removed `FromIterator` impls for much the same reason, they were awkward and hide multiple kinds of fallibility
- Removed `compress_recaster` because there were simply too many variables that can be tweaked, added documentation on `ArenaTrait::compress_with` on how to recreate a custom version

## [0.14.0] - 2025-02-10
### Changes
- Changed all `gen` to `generation` since it is reserved in edition 2024

## [0.13.0] - 2024-02-20
### Fixes
- Fixed that the `PartialEq` impl of `OrdArena` was indexing the wrong way and could cause panics
- Fixed more issues with `ptr_struct` import collisions

### Additions
- Added `OrdArena::find_similar_with`
- Added `OrdArena::advancer_starting_from`
- Added `PartialOrd` and `Ord` impls for `OrdArena`

### Changes
- Changed `OrdArena::min` and `max` to `first` and `last` to prevent a conflict with the `Ord` trait
- The debug and display impls from `ptr_struct` and `PtrNoGen` now use hexadecimal.

## [0.12.1] - 2023-08-29
### Fixes
- Fixed that `ptr_struct` did not write out the full `core::result::Result` which could lead to
  collisions

## [0.12.0] - 2023-08-29
### Crate
- `recasting` 0.2.1

### Additions
- Added `serde_support`
- Added `LinkNoGen` and `ChainArena` and made various performance improvements
- Added `SurjectArena::get_link_no_gen`
- Added `OrdArena::get_link_no_gen`
- Added `with_capacity` to all arenas
- Added `ChainArena::from_arena`
- Added `OrdArena::insert_inx_manual_unwrap` and `OrdArena::find_with`

### Changes
- Renamed all `*_ignore_gen` functions to `*_no_gen`
- Changed the signatures of various `OrdArena` functions

## [0.11.0] - 2023-08-20
### Fixes
- Fixed that the `Clone::clone_from` specialization on `OrdArena` was broken
- Fixed that the `Debug` impl of `PtrNoGen` was messed up

### Changes
- Undid the tuple grouping of key value pairs in `OrdArena`, because it wasn't worth it and will not
  be compatible with the future cache local version anyway.
- Added a `num` argument to the `OrdArena::*_linear` functions and changed their signatures
- Added some raw functions
- Renamed the `iterators` module to `arena_iterators`

### Additions
- Added `compress_and_shrink` and `compress_and_shrink_with` functions to all arenas
- Added `<_ as Ptr>::name()`
- Added the `recasting` crate and various impls for it
- Added `Recast<Self>` bound to `Ptr`
- Added `PartialEq` and `Eq` impls to the arenas
- Added `SurjectArena::clone_keys_to_arena`

## [0.10.0] - 2023-08-05
### Fixes
- Changed the `Index` and `IndexMut` impls of `ChainArena` to return `&T` and `&mut T` respectively,
  this removes an unintentional place where chains could be broken.

### Changes
- Replaced all `first_ptr`, `next_ptr`, and similar functions with the `Advance` paradigm
- Changed `Link::prev` and others to take `&self`, moved `ChainArena::get` and mutable versions to
  `ChainArena::get_link`, made `ChainArena::get` return just the `&T`.
- Changed order of returned parameters of the `replace_and_update_gen` functions
- Fixed `ChainArena::insert_start` and `ChainArena::insert_end` to return `Result` and actually
  return ownership on failure like the documentation says
- Some iterator structs have more parameters
- The pointer traits are now `unsafe` and should only be implemented through `ptr_struct`
- Slightly optimized `SurjectArena`
- Refactored iterator struct organization
- Added `Unpin + RefUnwindSafe + UnwindSafe` to the pointer traits

### Additions
- Added `OrdArena`
- Added `Advance`
- Added `ArenaTrait`
- Added several Arena cloning functions
- Added `PtrNoGen<P>`
- Added `ChainArena::replace_and_keep_gen` and `ChainArena::replace_and_update_gen`
- Added missing `IntoIterator` and `FromIterator` impls
- Added several hidden functions for getting entries while ignoring generation counters

## [0.9.0] - 2023-06-04
### Changes
- Completely overhauled `SurjectArena` to have three generic parameters

### Additions
- Added `ChainArena::insert_with`
- Added `ChainArena::next_chain_ptr`
- Added `ChainArena::iter_chain`

## [0.8.0] - 2023-05-09
### Fixes
- Fixed subtle blind spot in `ChainArena::_assert_invariants` involving single link cyclical chains
- Fixed that `ChainArena::invalidate` would break chain invariants, now it can update interlinks

### Changes
- Changed `&mut Link<PLink, T>` to `Link<PLink, &mut T>` in some `ChainArena` signatures, because
  even if the interlinks were not directly available the whole struct could be `mem::replaced` and
  the chain invariants broken

### Additions
- Added `SurjectArena`
- Added `ChainArena::remove_chain`
- Added some `_with` variation functions to `ChainArena`
- Added `Link::new`

## [0.7.0] - 2022-12-07
### Additions
- added `first_ptr` and `next_ptr` functions
- added `must_use` attributes where applicable

## [0.6.0] - 2022-08-02
### Changes
- Major overhaul of `Ptr`s that reduces `Ptr<P0>` down to just `P0` and allows for different index
  and generation number sizes. There is now just one `ptr_struct` macro for all use cases.
- Moved the iterator structs into their own module
- The `PartialOrd` on `Ptr`s now sorts first by the internal raw index followed by generation value

### Additions
- Added `swap` and `get2_mut` to `Arena`
- Added `ChainArena`

## [0.5.0] - 2022-05-31
### Additions
- Added `Default` bounds and impls for `Ptr` and `P`

## [0.4.1] - 2022-04-09
### Fixes
- Fixed that the `clear` function resulted in a broken freelist and could cause exponential capacity
  growth. I had a test to prevent cases like this but accidentally did not include the `clear`
  function. I have rechecked all functions to make sure none have been missed.

## [0.4.0] - 2022-01-17
### Changes
- Added `Send` and `Sync` bounds to `Ptr`
- Added an argument to `create` in `Arena::try_insert_with`
- The iteration structs are now public

### Additions
- Added Changelog
- Added `insert_with` to `Arena`
- New iterators for `Arena` were added
