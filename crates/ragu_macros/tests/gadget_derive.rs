use core::marker::PhantomData;

use ragu_core::{
    convert::{StripWires, WireMap},
    maybe::Empty,
    pasta::Fp,
};

/// The derive's expansion names `Ok`, `Send` and `FnOnce`; none of them may
/// resolve to an item at the derive site.
mod shadowed_prelude {
    use core::marker::PhantomData;

    use ragu_core::{
        drivers::{Driver, DriverValue},
        gadgets::Gadget,
    };

    #[allow(dead_code, non_snake_case)]
    fn Ok<T>(_: T) {}

    #[allow(dead_code)]
    trait Send {}

    #[allow(dead_code)]
    trait FnOnce {}

    #[derive(Gadget)]
    pub struct Hygienic<'dr, D: Driver<'dr>> {
        #[ragu(wire)]
        pub wire: D::Wire,
        #[ragu(value)]
        pub value: DriverValue<D, bool>,
        #[ragu(phantom)]
        pub marker: PhantomData<u32>,
    }
}

#[test]
fn derive_ignores_shadowed_prelude() -> ragu_core::Result<()> {
    let gadget = shadowed_prelude::Hygienic::<'_, PhantomData<Fp>> {
        wire: (),
        value: Empty,
        marker: PhantomData,
    };
    StripWires::remap(&gadget)?;

    Ok(())
}
