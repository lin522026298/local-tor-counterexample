module

public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.Tactic
import all Mathlib.Algebra.MonoidAlgebra.Defs

/-! Actual polynomial source and regular sequences for the fixed local Tor source. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace Gerstenhaber.LocalTorCounterexample

abbrev P := MvPolynomial (Fin 4) ℚ

def x : P := MvPolynomial.X 0
def y : P := MvPolynomial.X 1
def z : P := MvPolynomial.X 2
def w : P := MvPolynomial.X 3

def g1 : P := y ^ 4
def g2 : P := y ^ 2 * z ^ 2 + x ^ 2
def g3 : P := z ^ 4 + w ^ 2
def G : List P := [g1, g2, g3]

def q1 : P := x ^ 2
def q2 : P := w ^ 2
def q3 : P := y ^ 4 + y ^ 3 * z * w + x * z ^ 3 * w
def q4 : P := z ^ 4 + x * y ^ 3 * w + x * y * z ^ 3
def Q : List P := [q1, q2, q3, q4]
def qIdeal : Ideal P := Ideal.ofList Q

open Polynomial RingTheory.Sequence

private theorem regular_C {R : Type*} [CommRing R] {a : R}
    (ha : _root_.IsRegular a) : _root_.IsRegular (C a) := by
  have hleft : IsLeftRegular (C a) := by
    intro f g h
    ext n
    apply ha.left
    simpa only [coeff_C_mul] using congrArg (fun p : Polynomial R => p.coeff n) h
  exact ⟨hleft, fun f g h => hleft (by simpa only [mul_comm] using h)⟩

private theorem regular_mod_ker {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) (ha : _root_.IsRegular (f a)) :
    IsSMulRegular (R ⧸ RingHom.ker f) a := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro b hb
  change f b = 0
  apply ha.left
  change f (a * b) = 0 at hb
  simpa only [map_mul, mul_zero] using hb

private theorem regular_mod_ideal {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal R) (hI : RingHom.ker f = I)
    (a : R) (ha : _root_.IsRegular (f a)) :
    IsSMulRegular (R ⧸ (I • ⊤ : Submodule R R)) a := by
  have heq : (I • ⊤ : Submodule R R) = I := Ideal.mul_top I
  rw [heq, ← hI]
  exact regular_mod_ker f a ha

private theorem ker_comp_of_ker_eq_map {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (hf : Function.Surjective f)
    (I : Ideal R) (hg : RingHom.ker g = I.map f) :
    RingHom.ker (g.comp f) = RingHom.ker f ⊔ I := by
  change (RingHom.ker g).comap f = _
  rw [hg, Ideal.comap_map_of_surjective' f hf, sup_comm]

private theorem weaklyRegular_triple_of_maps {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T]
    (a b c : R) (ha : _root_.IsRegular a)
    (f : R →+* S) (hf : RingHom.ker f = Ideal.ofList [a])
    (hb : _root_.IsRegular (f b))
    (g : R →+* T) (hg : RingHom.ker g = Ideal.ofList [a, b])
    (hc : _root_.IsRegular (g c)) : IsWeaklyRegular R [a, b, c] := by
  constructor
  intro i hi
  have hi' : i < 3 := by simpa using hi
  interval_cases i
  · change IsSMulRegular (R ⧸ (Ideal.ofList [] • ⊤ : Submodule R R)) a
    exact regular_mod_ideal (RingHom.id R) (Ideal.ofList [])
      (by ext r; simp) a ha
  · change IsSMulRegular (R ⧸ (Ideal.ofList [a] • ⊤ : Submodule R R)) b
    exact regular_mod_ideal f (Ideal.ofList [a]) hf b hb
  · change IsSMulRegular (R ⧸ (Ideal.ofList [a, b] • ⊤ : Submodule R R)) c
    exact regular_mod_ideal g (Ideal.ofList [a, b]) hg c hc

abbrev Base := MvPolynomial (Fin 1) ℚ
instance instCommRingBase : CommRing Base := inferInstance
abbrev TY := Polynomial Base
instance instCommRingTY : CommRing TY := inferInstance
abbrev TX := Polynomial TY
instance instCommRingTX : CommRing TX := inferInstance
abbrev Tower := Polynomial TX
instance instCommRingTower : CommRing Tower := AddMonoidAlgebra.commRing

def coordPerm : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (![1, 2, 3, 0] : Fin 4 → Fin 4) (by decide)

/-- Variables are ordered w,x,y,z from the outside inward. -/
def towerEquiv : P ≃ₐ[ℚ] Tower :=
  (MvPolynomial.renameEquiv ℚ coordPerm).trans <|
    (MvPolynomial.finSuccEquiv ℚ 3).trans <|
      Polynomial.mapAlgEquiv <|
        (MvPolynomial.finSuccEquiv ℚ 2).trans <|
          Polynomial.mapAlgEquiv (MvPolynomial.finSuccEquiv ℚ 1)

def zz : Base := MvPolynomial.X 0
def aY : TY := X ^ 4
def bY : TY := X ^ 2 * C (zz ^ 2)
def aT : Tower := C (C aY)
def bT : Tower := C (X ^ 2 + C bY)
def cT : Tower := X ^ 2 + C (C (C (zz ^ 4)))

private theorem tower_x : towerEquiv x = C X := by
  have h41 : MvPolynomial.finSuccEquiv ℚ 3 (MvPolynomial.X 1) =
      C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
  simp [towerEquiv, x, coordPerm, h41, MvPolynomial.finSuccEquiv_X_zero]

private theorem tower_y : towerEquiv y = C (C X) := by
  have h42 : MvPolynomial.finSuccEquiv ℚ 3 (MvPolynomial.X 2) =
      C (MvPolynomial.X 1) := MvPolynomial.finSuccEquiv_X_succ (j := 1)
  have h31 : MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X 1) =
      C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
  simp [towerEquiv, y, coordPerm, h42, h31, MvPolynomial.finSuccEquiv_X_zero]

private theorem tower_z : towerEquiv z = C (C (C zz)) := by
  have h43 : MvPolynomial.finSuccEquiv ℚ 3 (MvPolynomial.X 3) =
      C (MvPolynomial.X 2) := MvPolynomial.finSuccEquiv_X_succ (j := 2)
  have h32 : MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X 2) =
      C (MvPolynomial.X 1) := MvPolynomial.finSuccEquiv_X_succ (j := 1)
  have h21 : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X 1) =
      C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
  simp [towerEquiv, z, coordPerm, zz, h43, h32, h21]

private theorem tower_w : towerEquiv w = X := by
  simp [towerEquiv, w, coordPerm, MvPolynomial.finSuccEquiv_X_zero]

abbrev IY : Ideal TY := Ideal.span {aY}
abbrev BY := TY ⧸ IY
instance instCommRingBY : CommRing BY := inferInstance
instance instCommRingPolyBY : CommRing (Polynomial BY) := AddMonoidAlgebra.commRing
instance instCommRingPolyPolyBY : CommRing (Polynomial (Polynomial BY)) :=
  AddMonoidAlgebra.commRing
def qY : TY →+* BY := Ideal.Quotient.mk IY
def mapY : Tower →+* Polynomial (Polynomial BY) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom qY)
def bX : Polynomial BY := X ^ 2 + C (qY bY)
abbrev BX := Polynomial BY ⧸ Ideal.span {bX}
instance instCommRingBX : CommRing BX := inferInstance
instance instCommRingPolyBX : CommRing (Polynomial BX) := AddMonoidAlgebra.commRing
def mapX : Polynomial (Polynomial BY) →+* Polynomial BX :=
  Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {bX}))

private theorem mapY_surjective : Function.Surjective mapY := by
  exact Polynomial.map_surjective _
    (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective)

private theorem ker_mapY : RingHom.ker mapY = Ideal.ofList [aT] := by
  simp [mapY, qY, Polynomial.ker_mapRingHom, Ideal.map_span,
    Set.image_singleton, aT]

private theorem mapY_bT : mapY bT = C bX := by
  simp [mapY, bT, bX]

private theorem ker_mapX_mapY :
    RingHom.ker (mapX.comp mapY) = Ideal.ofList [aT, bT] := by
  have hk : RingHom.ker mapX = (Ideal.span {bT}).map mapY := by
    simp [mapX, Polynomial.ker_mapRingHom, Ideal.map_span,
      Set.image_singleton, mapY_bT]
  rw [ker_comp_of_ker_eq_map mapY mapX mapY_surjective _ hk, ker_mapY]
  simp [Ideal.ofList_cons]

private theorem tower_G_weaklyRegular : IsWeaklyRegular Tower [aT, bT, cT] := by
  have ha : _root_.IsRegular aT := by
    exact regular_C (regular_C ((Polynomial.monic_X_pow 4).isRegular))
  have hb : _root_.IsRegular (mapY bT) := by
    rw [mapY_bT]
    exact regular_C ((Polynomial.monic_X_pow_add_C (qY bY) (by decide : 2 ≠ 0)).isRegular)
  have hc : _root_.IsRegular ((mapX.comp mapY) cT) := by
    simp only [mapX, mapY, cT, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
    exact (Polynomial.monic_X_pow_add_C
      (Ideal.Quotient.mk (Ideal.span {bX}) (C (qY (C (zz ^ 4)))))
      (by decide : 2 ≠ 0)).isRegular
  exact weaklyRegular_triple_of_maps aT bT cT ha mapY ker_mapY hb
    (mapX.comp mapY) ker_mapX_mapY hc

theorem G_isWeaklyRegular : IsWeaklyRegular P G := by
  have hG : G.map towerEquiv.toRingEquiv.toRingHom = [aT, bT, cT] := by
    simp [G, g1, g2, g3, tower_x, tower_y, tower_z, tower_w,
      aT, aY, bT, bY, cT, map_pow, map_mul, map_add, add_comm]
  have he : IsWeaklyRegular P G ↔
      IsWeaklyRegular Tower (G.map towerEquiv.toRingEquiv.toRingHom) :=
    towerEquiv.toAddEquiv.isWeaklyRegular_congr <|
      List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr <|
        fun a _ b => towerEquiv.map_mul a b
  apply he.mpr
  rw [hG]
  exact tower_G_weaklyRegular

/-- Evaluation at the actual common origin. -/
def origin : P →+* ℚ := MvPolynomial.eval (fun _ => 0)

def originIdeal : Ideal P := RingHom.ker origin

instance originIdeal_isMaximal : originIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective origin <| fun a =>
    ⟨MvPolynomial.C a, by simp [origin]⟩

theorem G_mem_originIdeal : ∀ a ∈ G, a ∈ originIdeal := by
  intro a ha
  simp only [G, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;>
    simp [originIdeal, origin, g1, g2, g3, x, y, z, w]

/-- The displayed polynomials form a genuine regular triple in the actual polynomial ring. -/
theorem G_isRegular : IsRegular P G := by
  refine ⟨G_isWeaklyRegular, ?_⟩
  intro h
  have ht : (⊤ : Ideal P) = Ideal.ofList G := h.trans (Ideal.mul_top _)
  have hle : Ideal.ofList G ≤ originIdeal := Ideal.span_le.mpr G_mem_originIdeal
  have h1 : (1 : P) ∈ Ideal.ofList G := ht ▸ (show (1 : P) ∈ (⊤ : Ideal P) from trivial)
  have hz : (1 : ℚ) = 0 := by
    have hm := hle h1
    change origin 1 = 0 at hm
    simp at hm
  exact one_ne_zero hz

/-- The actual localization at the common origin. -/
abbrev R := Localization.AtPrime originIdeal

def localG : List R := G.map (algebraMap P R)

/-- No regularity assumption is added when passing to the actual local source. -/
theorem localG_isRegular : IsRegular R localG :=
  G_isWeaklyRegular.isRegular_of_isLocalization_of_mem R originIdeal G_mem_originIdeal

instance source_isRegularLocalRing : IsRegularLocalRing R := inferInstance

private def originN (n : ℕ) : MvPolynomial (Fin n) ℚ →+* ℚ :=
  MvPolynomial.eval (fun _ => 0)

private theorem originN_surjective (n : ℕ) : Function.Surjective (originN n) :=
  fun a => ⟨MvPolynomial.C a, by simp [originN]⟩

private theorem originN_height (n : ℕ) : (RingHom.ker (originN n)).height = n := by
  induction n with
  | zero =>
      have hk : RingHom.ker (originN 0) = ⊥ := by
        ext p
        simp only [RingHom.mem_ker, Ideal.mem_bot]
        rw [MvPolynomial.eq_C_of_isEmpty p]
        simp [originN]
      rw [hk, Ideal.height_bot]
      rfl
  | succ n ih =>
      let f : Polynomial (MvPolynomial (Fin n) ℚ) →+* ℚ :=
        Polynomial.eval₂RingHom (originN n) 0
      let J : Ideal (Polynomial (MvPolynomial (Fin n) ℚ)) := RingHom.ker f
      have hf : Function.Surjective f := fun a =>
        ⟨C (MvPolynomial.C a), by simp [f, originN]⟩
      have : J.IsMaximal := RingHom.ker_isMaximal_of_surjective f hf
      have : J.LiesOver (RingHom.ker (originN n)) := by
        constructor
        ext p
        simp [Ideal.under_def, J, f, Polynomial.algebraMap_eq]
      have hcomp : f.comp (MvPolynomial.finSuccEquiv ℚ n).toRingEquiv.toRingHom =
          originN (n + 1) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          have hC : MvPolynomial.finSuccEquiv ℚ n (MvPolynomial.C a) =
              C (MvPolynomial.C a) := (MvPolynomial.finSuccEquiv ℚ n).commutes a
          change f (MvPolynomial.finSuccEquiv ℚ n (MvPolynomial.C a)) =
            originN (n + 1) (MvPolynomial.C a)
          rw [hC]
          simp [f, originN]
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [f, originN, MvPolynomial.finSuccEquiv_X_zero]
          · simp [f, originN, MvPolynomial.finSuccEquiv_X_succ]
      have hk : RingHom.ker (originN (n + 1)) =
          J.comap (MvPolynomial.finSuccEquiv ℚ n).toRingEquiv := by
        rw [← hcomp]
        rfl
      rw [hk, RingEquiv.height_comap,
        Polynomial.height_eq_height_add_one (RingHom.ker (originN n)) J, ih]
      norm_num

/-- The common-origin localization has dimension exactly four. -/
theorem source_ringKrullDim : ringKrullDim R = 4 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height originIdeal R]
  change ((RingHom.ker (originN 4)).height : WithBot ℕ∞) = 4
  rw [originN_height]
  rfl

end Gerstenhaber.LocalTorCounterexample
