module

public import Gerstenhaber.LocalTorCounterexample.Model16Data
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.FinCases

/-! The homogeneous sixteen-dimensional source is an actual commutative ring:
four successive dual-number extensions of ℚ. -/

@[expose] public section
noncomputable section

namespace Gerstenhaber.LocalTorCounterexample.Model16

open TrivSqZeroExt
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

def coefficients (a : C16) : I → ℚ := fun i =>
  match i.val with
  | 0 => a.fst.fst.fst.fst
  | 1 => a.fst.fst.fst.snd
  | 2 => a.fst.fst.snd.fst
  | 3 => a.fst.fst.snd.snd
  | 4 => a.fst.snd.fst.fst
  | 5 => a.fst.snd.fst.snd
  | 6 => a.fst.snd.snd.fst
  | 7 => a.fst.snd.snd.snd
  | 8 => a.snd.fst.fst.fst
  | 9 => a.snd.fst.fst.snd
  | 10 => a.snd.fst.snd.fst
  | 11 => a.snd.fst.snd.snd
  | 12 => a.snd.snd.fst.fst
  | 13 => a.snd.snd.fst.snd
  | 14 => a.snd.snd.snd.fst
  | _ => a.snd.snd.snd.snd

def ofCoordinates (f : I → ℚ) : C16 :=
  ⟨⟨⟨⟨f 0, f 1⟩, ⟨f 2, f 3⟩⟩, ⟨⟨f 4, f 5⟩, ⟨f 6, f 7⟩⟩⟩,
    ⟨⟨⟨f 8, f 9⟩, ⟨f 10, f 11⟩⟩, ⟨⟨f 12, f 13⟩, ⟨f 14, f 15⟩⟩⟩⟩

/-- Coefficients in the order `8x+4y+2z+w`. -/
def coordinates : C16 ≃ₗ[ℚ] (I → ℚ) where
  toFun := coefficients
  invFun := ofCoordinates
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' r a := by funext i; fin_cases i <;> rfl

def basisWord (b : I) : C16 := ofCoordinates (Pi.single b 1)

private def entryDecidable (f g : I → I → ℚ) : Decidable (∀ i j, f i j = g i j) :=
  @Nat.decidableForallFin 16 _ (fun i =>
    @Nat.decidableForallFin 16 _ (fun j =>
      (inferInstance : DecidableEq ℚ) (f i j) (g i j)))

private theorem entryCertificate (f g : I → I → ℚ)
    (h : @decide (∀ i j, f i j = g i j) (entryDecidable f g) = true) :
    ∀ i j, f i j = g i j := @of_decide_eq_true _ (entryDecidable f g) h

theorem coordinates_basisWord (b : I) : coordinates (basisWord b) = Pi.single b 1 := by
  exact coordinates.apply_symm_apply (Pi.single b 1)

def basis : Module.Basis I ℚ C16 := Module.Basis.ofEquivFun coordinates

theorem basis_eq_basisWord (b : I) : basis b = basisWord b := by
  apply coordinates.injective
  rw [basis, Module.Basis.coe_ofEquivFun]
  exact (coordinates.apply_symm_apply (Pi.single b 1)).trans (coordinates_basisWord b).symm

@[simp] theorem basis_repr_apply (a : C16) (i : I) : basis.repr a i = coordinates a i :=
  Module.Basis.ofEquivFun_repr_apply coordinates a i

theorem basis_repr_eq (a : C16) : (basis.repr a : I → ℚ) = coordinates a :=
  funext (basis_repr_apply a)

instance : FiniteDimensional ℚ C16 := coordinates.symm.finiteDimensional

theorem finrank_C16 : Module.finrank ℚ C16 = 16 := by
  simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis basis

def regular : C16 →ₐ[ℚ] Matrix I I ℚ := Algebra.leftMulMatrix basis

theorem regular_apply (a : C16) (i j : I) :
    regular a i j = coordinates (a * basisWord j) i := by
  rw [regular, Algebra.leftMulMatrix_eq_repr_mul, basis_repr_apply, basis_eq_basisWord]

theorem regular_mulVec (a b : C16) :
    regular a *ᵥ coordinates b = coordinates (a * b) := by
  have h := Algebra.leftMulMatrix_mulVec_repr basis a b
  rw [basis_repr_eq, basis_repr_eq] at h
  exact h

theorem coordinates_one : coordinates (1 : C16) = Pi.single 0 1 := by
  exact coordinates_basisWord (0 : I)

theorem regular_injective : Function.Injective regular := by
  intro a b h
  apply coordinates.injective
  have h' := congrArg (fun M => M *ᵥ coordinates 1) h
  simpa only [regular_mulVec, mul_one] using h'

/-- Multiplication by the squarefree monomial whose binary mask is `mask`. -/
def maskMatrixInt (mask : ℕ) : Matrix I I ℤ := fun i j =>
  if (j.val &&& mask) = 0 ∧ i.val = j.val + mask then 1 else 0

def XInt : Matrix I I ℤ := maskMatrixInt 8
def YInt : Matrix I I ℤ := maskMatrixInt 4
def ZInt : Matrix I I ℤ := maskMatrixInt 2
def WInt : Matrix I I ℤ := maskMatrixInt 1
def UInt : Matrix I I ℤ := maskMatrixInt 12 + maskMatrixInt 3
def VInt : Matrix I I ℤ := maskMatrixInt 10
def TInt : Matrix I I ℤ := maskMatrixInt 5

def castMatrix : Matrix I I ℤ →+* Matrix I I ℚ := (Int.castRingHom ℚ).mapMatrix

def X : Matrix I I ℚ := regular cx
def Y : Matrix I I ℚ := regular cy
def Z : Matrix I I ℚ := regular cz
def W : Matrix I I ℚ := regular cw
def U : Matrix I I ℚ := regular u
def V : Matrix I I ℚ := regular v
def T : Matrix I I ℚ := regular t

theorem X_eqInt : X = castMatrix XInt := by
  ext i j
  rw [X, regular_apply]
  exact entryCertificate (fun i j => coefficients (cx * basisWord j) i)
    (fun i j => (XInt i j : ℚ)) (by decide +kernel) i j

theorem Y_eqInt : Y = castMatrix YInt := by
  ext i j
  rw [Y, regular_apply]
  exact entryCertificate (fun i j => coefficients (cy * basisWord j) i)
    (fun i j => (YInt i j : ℚ)) (by decide +kernel) i j

theorem Z_eqInt : Z = castMatrix ZInt := by
  ext i j
  rw [Z, regular_apply]
  exact entryCertificate (fun i j => coefficients (cz * basisWord j) i)
    (fun i j => (ZInt i j : ℚ)) (by decide +kernel) i j

theorem W_eqInt : W = castMatrix WInt := by
  ext i j
  rw [W, regular_apply]
  exact entryCertificate (fun i j => coefficients (cw * basisWord j) i)
    (fun i j => (WInt i j : ℚ)) (by decide +kernel) i j

theorem U_eqInt : U = castMatrix UInt := by
  ext i j
  rw [U, regular_apply]
  exact entryCertificate (fun i j => coefficients (u * basisWord j) i)
    (fun i j => (UInt i j : ℚ)) (by decide +kernel) i j

theorem V_eqInt : V = castMatrix VInt := by
  ext i j
  rw [V, regular_apply]
  exact entryCertificate (fun i j => coefficients (v * basisWord j) i)
    (fun i j => (VInt i j : ℚ)) (by decide +kernel) i j

theorem T_eqInt : T = castMatrix TInt := by
  ext i j
  rw [T, regular_apply]
  exact entryCertificate (fun i j => coefficients (t * basisWord j) i)
    (fun i j => (TInt i j : ℚ)) (by decide +kernel) i j

end Gerstenhaber.LocalTorCounterexample.Model16
