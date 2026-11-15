module

public import Mathlib.Algebra.DualNumber

/-! The actual commutative source, independent of its coordinate matrices. -/

@[expose] public section

namespace Gerstenhaber.LocalTorCounterexample.Model16

abbrev D1 := DualNumber ℚ
abbrev D2 := DualNumber D1
abbrev D3 := DualNumber D2
abbrev C16 := DualNumber D3
abbrev I := Fin 16

open TrivSqZeroExt

instance commRingD1 : CommRing D1 := TrivSqZeroExt.commRing
instance commRingD2 : CommRing D2 := by
  letI : IsCentralScalar D1 D1 := CommSemigroup.isCentralScalar
  exact TrivSqZeroExt.commRing
instance commRingD3 : CommRing D3 := by
  letI : IsCentralScalar D2 D2 := CommSemigroup.isCentralScalar
  exact TrivSqZeroExt.commRing
instance commRingC16 : CommRing C16 := by
  letI : IsCentralScalar D3 D3 := CommSemigroup.isCentralScalar
  exact TrivSqZeroExt.commRing

/- Canonical parent shortcuts avoid the generic square-zero-extension instances
chasing componentwise scalar actions when a dual-number ring acts on itself. -/
instance (priority := 2000) ringD1 : Ring D1 := commRingD1.toRing
instance (priority := 2000) semiringD1 : Semiring D1 := commRingD1.toSemiring
instance (priority := 2000) monoidD1 : Monoid D1 := commRingD1.toMonoid
instance (priority := 2000) mulD1 : Mul D1 := commRingD1.toMul
instance (priority := 2000) ringD2 : Ring D2 := commRingD2.toRing
instance (priority := 2000) semiringD2 : Semiring D2 := commRingD2.toSemiring
instance (priority := 2000) monoidD2 : Monoid D2 := commRingD2.toMonoid
instance (priority := 2000) mulD2 : Mul D2 := commRingD2.toMul
instance (priority := 2000) ringD3 : Ring D3 := commRingD3.toRing
instance (priority := 2000) semiringD3 : Semiring D3 := commRingD3.toSemiring
instance (priority := 2000) monoidD3 : Monoid D3 := commRingD3.toMonoid
instance (priority := 2000) mulD3 : Mul D3 := commRingD3.toMul
instance (priority := 2000) ringC16 : Ring C16 := commRingC16.toRing
instance (priority := 2000) semiringC16 : Semiring C16 := commRingC16.toSemiring
instance (priority := 2000) monoidC16 : Monoid C16 := commRingC16.toMonoid
instance (priority := 2000) mulC16 : Mul C16 := commRingC16.toMul
instance (priority := 2000) algebraQD1 : Algebra ℚ D1 :=
  TrivSqZeroExt.algebra' ℚ ℚ ℚ
instance (priority := 2000) algebraQD2 : Algebra ℚ D2 :=
  TrivSqZeroExt.algebra' ℚ D1 D1
instance (priority := 2000) algebraQD3 : Algebra ℚ D3 :=
  TrivSqZeroExt.algebra' ℚ D2 D2
instance (priority := 2000) algebraQC16 : Algebra ℚ C16 :=
  TrivSqZeroExt.algebra' ℚ D3 D3

def cx : C16 := DualNumber.eps
def cy : C16 := inl (DualNumber.eps : D3)
def cz : C16 := inl (inl (DualNumber.eps : D2) : D3)
def cw : C16 := inl (inl (inl (DualNumber.eps : D1) : D2) : D3)

theorem cx_sq : cx ^ 2 = 0 := DualNumber.eps_pow_two

theorem cy_sq : cy ^ 2 = 0 := by
  change (inlHom D3 D3 (DualNumber.eps : D3)) ^ 2 = 0
  rw [← map_pow, DualNumber.eps_pow_two, map_zero]

theorem cz_sq : cz ^ 2 = 0 := by
  change (inlHom D3 D3 (inlHom D2 D2 (DualNumber.eps : D2))) ^ 2 = 0
  rw [← map_pow, ← map_pow, DualNumber.eps_pow_two, map_zero, map_zero]

theorem cw_sq : cw ^ 2 = 0 := by
  change (inlHom D3 D3 (inlHom D2 D2 (inlHom D1 D1 (DualNumber.eps : D1)))) ^ 2 = 0
  rw [← map_pow, ← map_pow, ← map_pow, DualNumber.eps_pow_two,
    map_zero, map_zero, map_zero]

def u : C16 := cx * cy + cz * cw
def v : C16 := cx * cz
def t : C16 := cy * cw

end Gerstenhaber.LocalTorCounterexample.Model16
