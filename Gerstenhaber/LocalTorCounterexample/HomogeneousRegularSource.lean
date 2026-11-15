module

public import Gerstenhaber.LocalTorCounterexample.RegularSource
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The homogeneous length-sixteen counterexample has a genuine regular triple. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace Gerstenhaber.LocalTorCounterexample

open Polynomial RingTheory.Sequence

def g16_1 : P := x ^ 2 + x * z
def g16_2 : P := w ^ 2 + y * w
def g16_3 : P := y ^ 2 + z ^ 2 + x * y + z * w
def G16 : List P := [g16_1, g16_2, g16_3]
def Q16 : List P := [x ^ 2, y ^ 2, z ^ 2, w ^ 2]

namespace HomogeneousSource

private theorem regular_C {S : Type*} [CommRing S] {a : S}
    (ha : _root_.IsRegular a) : _root_.IsRegular (C a) := by
  have hleft : IsLeftRegular (C a) := by
    intro f g h
    ext n
    apply ha.left
    simpa only [coeff_C_mul] using congrArg (fun p : Polynomial S => p.coeff n) h
  exact ⟨hleft, fun f g h => hleft (by simpa only [mul_comm] using h)⟩

private theorem monic_quadratic {S : Type*} [CommRing S] (a : S) :
    (X ^ 2 + C a * X : Polynomial S).Monic := by
  have hm := Polynomial.monic_X.mul (Polynomial.monic_X_add_C a)
  convert hm using 1; ring

private theorem regular_mod_ideal {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (I : Ideal S) (hI : RingHom.ker f = I)
    (a : S) (ha : _root_.IsRegular (f a)) :
    IsSMulRegular (S ⧸ (I • ⊤ : Submodule S S)) a := by
  have heq : (I • ⊤ : Submodule S S) = I := Ideal.mul_top I
  rw [heq, ← hI, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro b hb
  change f b = 0
  apply ha.left
  change f (a * b) = 0 at hb
  simpa only [map_mul, mul_zero] using hb

private theorem ker_comp_of_ker_eq_map {S T U : Type*}
    [CommRing S] [CommRing T] [CommRing U]
    (f : S →+* T) (g : T →+* U) (hf : Function.Surjective f)
    (I : Ideal S) (hg : RingHom.ker g = I.map f) :
    RingHom.ker (g.comp f) = RingHom.ker f ⊔ I := by
  change (RingHom.ker g).comap f = _
  rw [hg, Ideal.comap_map_of_surjective' f hf, sup_comm]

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

def xt : Tower := C X
def yt : Tower := C (C X)
def zt : Tower := C (C (C zz))
def wt : Tower := X
def aX : TX := X ^ 2 + C (C zz) * X
def firstT : Tower := C aX
def bt : Tower := X ^ 2 + C (C X) * X
def ct : Tower := yt ^ 2 + zt ^ 2 + xt * yt + zt * wt

abbrev A := AdjoinRoot aX
instance instCommRingA : CommRing A := inferInstance
instance instCommRingPolyA : CommRing (Polynomial A) := AddMonoidAlgebra.commRing
def F1 : Tower →+* Polynomial A := Polynomial.mapRingHom (AdjoinRoot.mk aX)
def bA : Polynomial A := bt.map (AdjoinRoot.mk aX)
abbrev E := AdjoinRoot bA
instance instCommRingE : CommRing E := inferInstance
def F2 : Tower →+* E := (AdjoinRoot.mk bA).comp F1

private theorem aX_monic : aX.Monic := monic_quadratic (C zz)
private theorem bt_monic : bt.Monic := monic_quadratic (C X)
private theorem bA_monic : bA.Monic := bt_monic.map _

private theorem F1_surjective : Function.Surjective F1 :=
  Polynomial.map_surjective _ Ideal.Quotient.mk_surjective

private theorem ker_F1 : RingHom.ker F1 = Ideal.ofList [firstT] := by
  have hk : RingHom.ker (AdjoinRoot.mk aX) = Ideal.span {aX} := by
    ext p
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [F1, Polynomial.ker_mapRingHom, hk, Ideal.map_span, Set.image_singleton]
  simp [firstT]

private theorem F1_bt : F1 bt = bA := rfl

private theorem ker_F2 : RingHom.ker F2 = Ideal.ofList [firstT, bt] := by
  have hk : RingHom.ker (AdjoinRoot.mk bA) = (Ideal.span {bt}).map F1 := by
    have hkb : RingHom.ker (AdjoinRoot.mk bA) = Ideal.span {bA} := by
      ext p
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [hkb, Ideal.map_span, Set.image_singleton, F1_bt]
  rw [F2, ker_comp_of_ker_eq_map F1 _ F1_surjective _ hk, ker_F1]
  simp [Ideal.ofList_cons]

private theorem F2_const (r : TY) : F2 (C (C r)) = algebraMap TY E r := by
  dsimp only [F2, F1, RingHom.comp_apply, Polynomial.coe_mapRingHom]
  rw [Polynomial.map_C]
  rfl

private theorem F2_first : F2 firstT = 0 := by
  change firstT ∈ RingHom.ker F2
  rw [ker_F2]
  exact Ideal.subset_span (by simp)

private theorem F2_bt : F2 bt = 0 := by
  change bt ∈ RingHom.ker F2
  rw [ker_F2]
  exact Ideal.subset_span (by simp)

private theorem norm_identity {S : Type*} [CommRing S] (s h a b : S)
    (ha : a * (a + h) = 0) (hb : b * (b + h) = 0) :
    (s + a + b) * ((s - h - a + b) * (s - h + a - b) *
      (s - 2 * h - a - b)) = s * (s - h) ^ 2 * (s - 2 * h) := by
  have h1 : (s + a + b) * (s - h - a + b) = (s - h) * (s + 2 * b) := by
    linear_combination hb - ha
  have h2 : (s - h + a - b) * (s - 2 * h - a - b) =
      (s - h) * (s - 2 * h - 2 * b) := by
    linear_combination hb - ha
  have h3 : (s + 2 * b) * (s - 2 * h - 2 * b) = s * (s - 2 * h) := by
    linear_combination -4 * hb
  calc
    _ = ((s + a + b) * (s - h - a + b)) *
        ((s - h + a - b) * (s - 2 * h - a - b)) := by ring
    _ = (s - h) ^ 2 * ((s + 2 * b) * (s - 2 * h - 2 * b)) := by rw [h1, h2]; ring
    _ = _ := by rw [h3]; ring

def ss : TY := X ^ 2 + C (zz ^ 2)
def hh : TY := X * C zz
def norm : TY := ss * (ss - hh) ^ 2 * (ss - 2 * hh)

private theorem norm_ne_zero : norm ≠ 0 := by
  have h0 : ss ≠ 0 := by
    intro h
    have hc := congrArg (fun p : TY => p.coeff 2) h
    simp only [ss, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_zero] at hc
    norm_num at hc
  have h1 : ss - hh ≠ 0 := by
    intro h
    have hc := congrArg (fun p : TY => p.coeff 2) h
    simp only [ss, hh, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_mul_C,
      Polynomial.coeff_X, Polynomial.coeff_zero] at hc
    norm_num at hc
  have h2 : ss - 2 * hh ≠ 0 := by
    intro h
    have hc := congrArg (fun p : TY => p.coeff 2) h
    simp only [ss, hh, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_mul_C,
      Polynomial.coeff_X, Polynomial.coeff_ofNat_mul, Polynomial.coeff_zero] at hc
    norm_num at hc
  exact mul_ne_zero (mul_ne_zero h0 (pow_ne_zero _ h1)) h2

private theorem F2_ct_regular : _root_.IsRegular (F2 ct) := by
  have : Module.Free TY A := aX_monic.free_adjoinRoot
  have : Module.Free A E := bA_monic.free_adjoinRoot
  have : Module.Flat TY E := Module.Flat.trans TY A E
  have hbaseRegular : IsSMulRegular TY norm :=
    (_root_.IsRegular.of_ne_zero norm_ne_zero).left
  have hn : IsSMulRegular E (algebraMap TY E norm) := hbaseRegular.of_flat
  have hleft : IsLeftRegular (algebraMap TY E norm) := by
    intro a b h
    apply hn
    simpa only [smul_eq_mul] using h
  have hn' : _root_.IsRegular (algebraMap TY E norm) :=
    ⟨hleft, fun a b h => hleft (by simpa only [mul_comm] using h)⟩
  let xx := F2 xt
  let yy := F2 yt
  let zz' := F2 zt
  let ww := F2 wt
  have hx : xx ^ 2 + xx * zz' = 0 := by
    have hpoly : firstT = xt ^ 2 + xt * zt := by
      simp only [firstT, aX, xt, zt, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
      ring
    have h := F2_first
    rw [hpoly, map_add, map_pow, map_mul] at h
    exact h
  have hw : ww ^ 2 + yy * ww = 0 := by
    have h := F2_bt
    rw [show bt = wt ^ 2 + yt * wt from rfl, map_add, map_pow, map_mul] at h
    exact h
  have ha : (xx * yy) * (xx * yy + yy * zz') = 0 := by
    calc
      _ = yy ^ 2 * (xx ^ 2 + xx * zz') := by ring
      _ = 0 := by rw [hx]; ring
  have hb : (zz' * ww) * (zz' * ww + yy * zz') = 0 := by
    calc
      _ = zz' ^ 2 * (ww ^ 2 + yy * ww) := by ring
      _ = 0 := by rw [hw]; ring
  have hf : F2 ct = (yy ^ 2 + zz' ^ 2) + xx * yy + zz' * ww := by
    simp [ct, xx, yy, zz', ww]
  have hbase : algebraMap TY E norm =
      (yy ^ 2 + zz' ^ 2) * ((yy ^ 2 + zz' ^ 2) - yy * zz') ^ 2 *
        ((yy ^ 2 + zz' ^ 2) - 2 * (yy * zz')) := by
    have htwo : algebraMap TY E (2 : TY) = (2 : E) := by
      simpa only [one_add_one_eq_two, map_one] using
        (map_add (algebraMap TY E) (1 : TY) 1)
    simp only [norm, ss, hh, map_mul, map_sub, map_pow, map_add]
    rw [htwo, ← F2_const X, ← F2_const (C zz)]
    simp [yy, zz', yt, zt]
  have heq := norm_identity (yy ^ 2 + zz' ^ 2) (yy * zz') (xx * yy) (zz' * ww) ha hb
  rw [← hf, ← hbase] at heq
  exact (heq.symm ▸ hn').of_mul_left

theorem tower_regular : IsWeaklyRegular Tower [firstT, bt, ct] := by
  constructor
  intro i hi
  have hi' : i < 3 := by simpa using hi
  interval_cases i
  · change IsSMulRegular (Tower ⧸ (Ideal.ofList [] • ⊤ : Submodule Tower Tower)) firstT
    apply regular_mod_ideal (RingHom.id Tower) (Ideal.ofList []) (by ext r; simp)
    exact regular_C aX_monic.isRegular
  · change IsSMulRegular (Tower ⧸ (Ideal.ofList [firstT] • ⊤ : Submodule Tower Tower)) bt
    apply regular_mod_ideal F1 _ ker_F1
    exact bA_monic.isRegular
  · change IsSMulRegular (Tower ⧸ (Ideal.ofList [firstT, bt] • ⊤ : Submodule Tower Tower)) ct
    exact regular_mod_ideal F2 _ ker_F2 ct F2_ct_regular

theorem G16_weak : IsWeaklyRegular P G16 := by
  have hG : G16.map towerEquiv.toRingEquiv.toRingHom = [firstT, bt, ct] := by
    simp [G16, g16_1, g16_2, g16_3, tower_x, tower_y, tower_z, tower_w,
      firstT, aX, bt, ct, xt, yt, zt, wt, map_add, map_mul, map_pow]
    ; ring
  have he : IsWeaklyRegular P G16 ↔
      IsWeaklyRegular Tower (G16.map towerEquiv.toRingEquiv.toRingHom) :=
    towerEquiv.toAddEquiv.isWeaklyRegular_congr <|
      List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr <|
        fun a _ b => towerEquiv.map_mul a b
  apply he.mpr
  rw [hG]
  exact tower_regular

end HomogeneousSource

theorem G16_mem_originIdeal : ∀ a ∈ G16, a ∈ originIdeal := by
  intro a ha
  simp only [G16, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;>
    simp [originIdeal, origin, g16_1, g16_2, g16_3, x, y, z, w]

theorem G16_isRegular : IsRegular P G16 := by
  refine ⟨HomogeneousSource.G16_weak, ?_⟩
  intro h
  have ht : (⊤ : Ideal P) = Ideal.ofList G16 := h.trans (Ideal.mul_top _)
  have hle : Ideal.ofList G16 ≤ originIdeal := Ideal.span_le.mpr G16_mem_originIdeal
  have h1 : (1 : P) ∈ Ideal.ofList G16 :=
    ht ▸ (show (1 : P) ∈ (⊤ : Ideal P) from trivial)
  have hm := hle h1
  change origin 1 = 0 at hm
  simp at hm

def localG16 : List R := G16.map (algebraMap P R)

theorem localG16_isRegular : IsRegular R localG16 :=
  HomogeneousSource.G16_weak.isRegular_of_isLocalization_of_mem R originIdeal G16_mem_originIdeal

namespace SquareSource

def squareIdeal (s : Set (Fin 4)) : Ideal P :=
  Ideal.span ((fun i : Fin 4 => (MvPolynomial.X i : P) ^ 2) '' s)

private theorem mem_squareIdeal (s : Set (Fin 4)) (p : P) :
    p ∈ squareIdeal s ↔
      ∀ e ∈ p.support, ∃ j ∈ s, 2 ≤ e j := by
  have hgen : ((fun i : Fin 4 => (MvPolynomial.X i : P) ^ 2) '' s) =
      (fun e => MvPolynomial.monomial e (1 : ℚ)) ''
        ((fun i : Fin 4 => Finsupp.single i 2) '' s) := by
    rw [Set.image_image]
    congr 1
    funext i
    exact MvPolynomial.X_pow_eq_monomial
  rw [squareIdeal, hgen, MvPolynomial.mem_ideal_span_monomial_image]
  simp only [Set.exists_mem_image, Finsupp.single_le_iff]

private theorem regular_square_mod (s : Set (Fin 4)) (i : Fin 4) (hi : i ∉ s) :
    IsSMulRegular (P ⧸ (squareIdeal s • ⊤ : Submodule P P))
      ((MvPolynomial.X i : P) ^ 2) := by
  have heq : (squareIdeal s • ⊤ : Submodule P P) = squareIdeal s := Ideal.mul_top _
  rw [heq, isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro p hp
  change (MvPolynomial.X i ^ 2 * p) ∈ squareIdeal s at hp
  rw [mem_squareIdeal] at hp ⊢
  intro e he
  have hep : Finsupp.single i 2 + e ∈ (MvPolynomial.X i ^ 2 * p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp he
  obtain ⟨j, hj, hb⟩ := hp _ hep
  refine ⟨j, hj, ?_⟩
  have hji : j ≠ i := by
    intro h
    exact hi (h ▸ hj)
  simpa [Finsupp.single_apply, Ne.symm hji] using hb

private theorem regular_square_mod_of_eq (I : Ideal P) (s : Set (Fin 4))
    (hI : I = squareIdeal s) (i : Fin 4) (hi : i ∉ s) :
    IsSMulRegular (P ⧸ (I • ⊤ : Submodule P P)) ((MvPolynomial.X i : P) ^ 2) := by
  subst I
  exact regular_square_mod s i hi

theorem Q16_weak : IsWeaklyRegular P Q16 := by
  constructor
  intro i hi
  have hi' : i < 4 := by simpa [Q16] using hi
  interval_cases i
  · exact regular_square_mod_of_eq (Ideal.ofList (Q16.take 0)) ∅
      (by simp [Q16, squareIdeal]) 0 (by simp)
  · exact regular_square_mod_of_eq (Ideal.ofList (Q16.take 1)) {0}
      (by simp [Q16, squareIdeal, x]) 1 (by simp)
  · exact regular_square_mod_of_eq (Ideal.ofList (Q16.take 2)) {0, 1}
      (by simp [Q16, squareIdeal, x, y, Ideal.ofList_cons, Ideal.span_insert])
      2 (by simp)
  · exact regular_square_mod_of_eq (Ideal.ofList (Q16.take 3)) {0, 1, 2}
      (by simp [Q16, squareIdeal, x, y, z, Ideal.ofList_cons, Ideal.span_insert])
      3 (by simp)

end SquareSource

theorem Q16_mem_originIdeal : ∀ a ∈ Q16, a ∈ originIdeal := by
  intro a ha
  simp only [Q16, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp [originIdeal, origin, x, y, z, w]

theorem Q16_isRegular : IsRegular P Q16 := by
  refine ⟨SquareSource.Q16_weak, ?_⟩
  intro h
  have ht : (⊤ : Ideal P) = Ideal.ofList Q16 := h.trans (Ideal.mul_top _)
  have hle : Ideal.ofList Q16 ≤ originIdeal := Ideal.span_le.mpr Q16_mem_originIdeal
  have h1 : (1 : P) ∈ Ideal.ofList Q16 :=
    ht ▸ (show (1 : P) ∈ (⊤ : Ideal P) from trivial)
  have hm := hle h1
  change origin 1 = 0 at hm
  simp at hm

def localQ16Sequence : List R := Q16.map (algebraMap P R)

theorem localQ16Sequence_isRegular : IsRegular R localQ16Sequence :=
  SquareSource.Q16_weak.isRegular_of_isLocalization_of_mem R originIdeal Q16_mem_originIdeal

end Gerstenhaber.LocalTorCounterexample
