#![no_std]
#![no_main]

use triple_arena::{Arena, StackBacking, ptr_struct, traits::*};

ptr_struct!(P0);
ptr_struct!(P1());

// this is never run, it only has to link
#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    let mut a = Arena::<P0, (), StackBacking<128>>::new();
    let _p0 = a.insert(());
    let mut b = a.clone();
    b.clone_from(&a);
    loop {}
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
