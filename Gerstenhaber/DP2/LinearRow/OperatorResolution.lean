module

public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.TensorProduct.Finite
public import Gerstenhaber.DP2.LinearRow.ProjectiveSyzygy
public import Lean.Elab.Tactic.Omega

/-!
The actual displacement resolution for a module with a coordinate
operator. Iterating it supplies the two-variable free comparison
resolution used in the full linear-row determinant proof.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false

namespace Gerstenhaber.DP2.LinearRow
open Polynomial
open scoped TensorProduct

variable {B M : Type*} [CommRing B] [AddCommGroup M] [Module B M]

/-- Coefficientwise extension of a module operator to polynomials. -/
def polynomialOperatorLift (φ : Module.End B M) :
    Module.End B[X] (PolynomialModule B M) where
  __ := PolynomialModule.map B φ
  map_smul' p q := by
    simpa using PolynomialModule.map_smul B φ p q

/-- Extension of an actual coefficient-module map, not only an endomorphism. -/
def polynomialMap {N : Type*} [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) : PolynomialModule B M →ₗ[B[X]] PolynomialModule B N where
  __ := PolynomialModule.map B f
  map_smul' p q := by simpa using PolynomialModule.map_smul B f p q

@[simp] theorem polynomialMap_single {N : Type*} [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) (n : ℕ) (m : M) :
    polynomialMap f (PolynomialModule.single B n m)=
      PolynomialModule.single B n (f m) := PolynomialModule.map_single B f n m

@[simp] theorem polynomialMap_coeff {N : Type*} [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) (p : PolynomialModule B M) (n : ℕ) :
    (polynomialMap f p).coeff n=f (p.coeff n) := rfl

theorem polynomialMap_mem_range_iff {N : Type*} [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) (q : PolynomialModule B N) :
    q ∈ LinearMap.range (polynomialMap f) ↔
      ∀ n, q.coeff n ∈ LinearMap.range f := by
  constructor
  · rintro ⟨p,rfl⟩ n
    exact ⟨p.coeff n,rfl⟩
  · intro h
    have h' : q.coeff ∈ Set.range (Finsupp.mapRange f f.map_zero) := by
      rw [Finsupp.range_mapRange]
      exact h
    obtain ⟨p,hp⟩ := h'
    exact ⟨PolynomialModule.ofCoeff B p,PolynomialModule.coeff_injective hp⟩

theorem polynomialMap_surjective {N : Type*} [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) (hf : Function.Surjective f) :
    Function.Surjective (polynomialMap f) := by
  intro q
  apply (polynomialMap_mem_range_iff f q).mpr
  intro n
  exact hf (q.coeff n)

theorem polynomialMap_exact {N P : Type*} [AddCommGroup N] [Module B N]
    [AddCommGroup P] [Module B P] (f : M →ₗ[B] N) (g : N →ₗ[B] P)
    (hexact : LinearMap.range f=LinearMap.ker g) :
    LinearMap.range (polynomialMap f)=LinearMap.ker (polynomialMap g) := by
  ext q
  rw [polynomialMap_mem_range_iff]
  constructor
  · intro h
    apply PolynomialModule.coeff_injective
    ext n
    change g (q.coeff n)=0
    have hn : q.coeff n ∈ LinearMap.ker g := by rw [←hexact]; exact h n
    exact hn
  · intro h n
    rw [hexact]
    have hn := congrArg (fun p : PolynomialModule B P => p.coeff n) h
    exact hn

theorem polynomialMap_injective {N : Type*} [AddCommGroup N] [Module B N]
    (f : M →ₗ[B] N) (hf : Function.Injective f) :
    Function.Injective (polynomialMap f) := by
  intro p q hpq
  apply PolynomialModule.coeff_injective
  ext n
  apply hf
  exact congrArg (fun p : PolynomialModule B N => p.coeff n) hpq

theorem polynomialModule_projective [Module.Projective B M] :
    Module.Projective B[X] (PolynomialModule B M) :=
  Module.Projective.of_equiv'
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M)

theorem polynomialModule_free [Module.Free B M] :
    Module.Free B[X] (PolynomialModule B M) :=
  Module.Free.of_equiv
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M)

theorem polynomialModule_finite [Module.Finite B M] :
    Module.Finite B[X] (PolynomialModule B M) := by
  letI : Module.Finite B[X] (B[X] ⊗[B] M) := inferInstance
  exact Module.Finite.equiv
    (PolynomialModule.polynomialTensorProductLEquivPolynomialModule B M)

/-- `X-φ`, with its actual polynomial-linear action. -/
def polynomialDifference (φ : Module.End B M) :
    Module.End B[X] (PolynomialModule B M) :=
  LinearMap.lsmul B[X] (PolynomialModule B M) X-polynomialOperatorLift φ

def polynomialOperatorEvaluation (φ : Module.End B M) :
    PolynomialModule B M →ₗ[B] M :=
  (Finsupp.lsum B (fun n : ℕ => φ^n)).comp
    (PolynomialModule.coeffLinearEquiv B B).toLinearMap

@[simp] theorem polynomialOperatorEvaluation_single
    (φ : Module.End B M) (n : ℕ) (m : M) :
    polynomialOperatorEvaluation φ (PolynomialModule.single B n m)=(φ^n) m := by
  simp [polynomialOperatorEvaluation]

@[simp] theorem polynomialOperatorLift_single
    (φ : Module.End B M) (n : ℕ) (m : M) :
    polynomialOperatorLift φ (PolynomialModule.single B n m)=
      PolynomialModule.single B n (φ m) := by
  exact PolynomialModule.map_single B φ n m

theorem polynomialDifference_single (φ : Module.End B M) (n : ℕ) (m : M) :
    polynomialDifference φ (PolynomialModule.single B n m)=
      PolynomialModule.single B (n+1) m-PolynomialModule.single B n (φ m) := by
  change (X : B[X]) • PolynomialModule.single B n m-
    polynomialOperatorLift φ (PolynomialModule.single B n m)=_
  simp [Polynomial.X,PolynomialModule.monomial_smul_single,Nat.add_comm]

theorem polynomialOperatorEvaluation_X (φ : Module.End B M)
    (p : PolynomialModule B M) :
    polynomialOperatorEvaluation φ ((X : B[X]) • p)=
      φ (polynomialOperatorEvaluation φ p) := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp [smul_add,hp,hq]
  | single n m =>
    simp [Polynomial.X,PolynomialModule.monomial_smul_single,Nat.add_comm,
      pow_succ']

theorem polynomialOperatorEvaluation_difference (φ : Module.End B M)
    (p : PolynomialModule B M) :
    polynomialOperatorEvaluation φ (polynomialDifference φ p)=0 := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp,hq]
  | single n m =>
    rw [polynomialDifference_single,map_sub]
    simp [pow_succ]

theorem polynomial_remainder_mem_range (φ : Module.End B M)
    (p : PolynomialModule B M) :
    p-PolynomialModule.single B 0 (polynomialOperatorEvaluation φ p) ∈
      LinearMap.range (polynomialDifference φ) := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq =>
    have h := (LinearMap.range (polynomialDifference φ)).add_mem hp hq
    simpa only [map_add,PolynomialModule.single_add,add_sub_add_comm] using h
  | single n m =>
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      have h₁ : polynomialDifference φ (PolynomialModule.single B n m) ∈
          LinearMap.range (polynomialDifference φ) := LinearMap.mem_range_self _ _
      have h₂ := ih (φ m)
      have h := (LinearMap.range (polynomialDifference φ)).add_mem h₁ h₂
      simp only [polynomialDifference_single,polynomialOperatorEvaluation_single] at h ⊢
      rw [sub_add_sub_cancel] at h
      simpa [pow_succ] using h

theorem polynomialOperatorEvaluation_exact (φ : Module.End B M) :
    LinearMap.range ((polynomialDifference φ).restrictScalars B)=
      LinearMap.ker (polynomialOperatorEvaluation φ) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact polynomialOperatorEvaluation_difference φ q
  · intro hp
    have h := polynomial_remainder_mem_range φ p
    have he : polynomialOperatorEvaluation φ p=0 := hp
    rw [he,PolynomialModule.single_zero,sub_zero] at h
    obtain ⟨q,hq⟩ := h
    exact ⟨q,hq⟩

theorem polynomialOperatorEvaluation_surjective (φ : Module.End B M) :
    Function.Surjective (polynomialOperatorEvaluation φ) := by
  intro m
  exact ⟨PolynomialModule.single B 0 m,by simp⟩

theorem polynomialDifference_coeff_succ (φ : Module.End B M)
    (p : PolynomialModule B M) (n : ℕ) :
    (polynomialDifference φ p).coeff (n+1)=p.coeff n-φ (p.coeff (n+1)) := by
  change ((X : B[X]) • p).coeff (n+1)-φ (p.coeff (n+1))=_
  congr 1
  simp [Polynomial.X,PolynomialModule.monomial_smul_apply]

theorem polynomialDifference_injective (φ : Module.End B M) :
    Function.Injective (polynomialDifference φ) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm
  · intro p hp
    have hp0 : polynomialDifference φ p=0 := hp
    have hrec (n : ℕ) : p.coeff n=φ (p.coeff (n+1)) := by
      have h := congrArg (fun q : PolynomialModule B M => q.coeff (n+1)) hp0
      rw [polynomialDifference_coeff_succ] at h
      exact sub_eq_zero.mp h
    have hit (l n : ℕ) : p.coeff n=(φ^l) (p.coeff (n+l)) := by
      induction l generalizing n with
      | zero => simp
      | succ l ih =>
        rw [hrec n,ih (n+1)]
        simp [pow_succ',Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    let d := p.coeff.support.sup id+1
    have hbound (n : ℕ) (hn : d≤n) : p.coeff n=0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hmem
      have hle : n≤p.coeff.support.sup id := Finset.le_sup (f:=id) hmem
      dsimp [d] at hn
      omega
    apply (show p=0 from ?_)
    apply PolynomialModule.coeff_injective
    ext n
    rw [hit d n,hbound (n+d) (by omega)]
    simp
  · exact bot_le

/-- The augmentation is polynomial-linear for the operator action on
its target; the exactness above is therefore an actual module resolution. -/
def polynomialOperatorAugmentation (φ : Module.End B M) :
    PolynomialModule B M →ₗ[B[X]] Module.AEval' φ where
  __ := (Module.AEval'.of φ).toLinearMap.comp (polynomialOperatorEvaluation φ)
  map_smul' p q := by
    change polynomialOperatorEvaluation φ (p • q)=
      (Polynomial.aeval φ p) (polynomialOperatorEvaluation φ q)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [add_smul,hp,hq]
    | monomial n b =>
      induction q using PolynomialModule.induction_linear with
      | zero => simp
      | add q r hq hr => simp [smul_add,hq,hr]
      | single i m =>
        simp [PolynomialModule.monomial_smul_single,Polynomial.aeval_monomial,
          pow_add,mul_apply_eq_comp]

theorem polynomialOperatorAugmentation_surjective (φ : Module.End B M) :
    Function.Surjective (polynomialOperatorAugmentation φ) := by
  exact (Module.AEval'.of φ).surjective.comp
    (polynomialOperatorEvaluation_surjective φ)

theorem polynomialOperatorAugmentation_exact (φ : Module.End B M) :
    LinearMap.range (polynomialDifference φ)=
      LinearMap.ker (polynomialOperatorAugmentation φ) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    change Module.AEval'.of φ (polynomialOperatorEvaluation φ
      (polynomialDifference φ q))=0
    rw [polynomialOperatorEvaluation_difference]
    exact (Module.AEval'.of φ).map_zero
  · intro hp
    have hp0 : polynomialOperatorEvaluation φ p=0 := by
      exact (Module.AEval'.of φ).injective hp
    have h := polynomial_remainder_mem_range φ p
    simpa only [hp0,PolynomialModule.single_zero,sub_zero] using h

def polynomialCoordinateOperator [Module B[X] M] [IsScalarTower B B[X] M] :
    Module.End B M := (LinearMap.lsmul B[X] M X).restrictScalars B

def polynomialCoordinateEquiv [Module B[X] M] [IsScalarTower B B[X] M] :
    Module.AEval' (polynomialCoordinateOperator (B:=B) (M:=M)) ≃ₗ[B[X]] M :=
  LinearEquiv.ofAEval (polynomialCoordinateOperator (B:=B) (M:=M))
    (LinearEquiv.refl B M) (by intro m; rfl)

/-- The actual augmentation to an existing polynomial-ring module. -/
def polynomialAugmentation [Module B[X] M] [IsScalarTower B B[X] M] :
    PolynomialModule B M →ₗ[B[X]] M :=
  (polynomialCoordinateEquiv (B:=B) (M:=M)).toLinearMap.comp
    (polynomialOperatorAugmentation (polynomialCoordinateOperator (B:=B) (M:=M)))

theorem polynomialAugmentation_single [Module B[X] M] [IsScalarTower B B[X] M]
    (n : ℕ) (m : M) :
    polynomialAugmentation (PolynomialModule.single B n m)=(X^n : B[X]) • m := by
  change polynomialOperatorEvaluation (polynomialCoordinateOperator (B:=B) (M:=M))
    (PolynomialModule.single B n m)=_
  rw [polynomialOperatorEvaluation_single]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_smul]
    change (X : B[X]) • ((polynomialCoordinateOperator (B:=B) (M:=M))^n) m=_
    rw [ih]

theorem polynomialAugmentation_surjective [Module B[X] M] [IsScalarTower B B[X] M] :
    Function.Surjective (polynomialAugmentation (B:=B) (M:=M)) :=
  (polynomialCoordinateEquiv (B:=B) (M:=M)).surjective.comp
    (polynomialOperatorAugmentation_surjective _)

theorem polynomialAugmentation_exact [Module B[X] M] [IsScalarTower B B[X] M] :
    LinearMap.range (polynomialDifference (polynomialCoordinateOperator (B:=B) (M:=M)))=
      LinearMap.ker (polynomialAugmentation (B:=B) (M:=M)) := by
  rw [polynomialAugmentation,LinearEquiv.ker_comp]
  exact polynomialOperatorAugmentation_exact _

theorem polynomialAugmentation_natural [Module B[X] M] [IsScalarTower B B[X] M]
    (ψ : Module.End B[X] M) :
    (polynomialAugmentation (B:=B) (M:=M)).comp
      (polynomialOperatorLift (ψ.restrictScalars B))=
      ψ.comp (polynomialAugmentation (B:=B) (M:=M)) := by
  ext p
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simpa only [map_add] using congrArg₂ HAdd.hAdd hp hq
  | single n m =>
    simp only [LinearMap.comp_apply,polynomialOperatorLift_single,
      polynomialAugmentation_single,LinearMap.restrictScalars_apply]
    exact (ψ.map_smul (X^n) m).symm

theorem polynomialDifference_natural {N : Type*} [AddCommGroup N] [Module B N]
    (φ : Module.End B M) (ψ : Module.End B N) (f : M →ₗ[B] N)
    (hf : f.comp φ=ψ.comp f) :
    (polynomialMap f).comp (polynomialDifference φ)=
      (polynomialDifference ψ).comp (polynomialMap f) := by
  apply LinearMap.ext
  intro p
  change polynomialMap f ((X : B[X]) • p-polynomialOperatorLift φ p)=
    (X : B[X]) • polynomialMap f p-polynomialOperatorLift ψ (polynomialMap f p)
  rw [map_sub,map_smul]
  congr 1
  apply PolynomialModule.coeff_injective
  ext n
  exact DFunLike.congr_fun hf (p.coeff n)

def regularPairDifferential (d e : Module.End B M) : (M × M) →ₗ[B] M := d.coprod e

def regularPairRelation (d e : Module.End B M) : M →ₗ[B] (M × M) := (-e).prod d

/-- Exactness of the actual two-coordinate Koszul syzygy, derived from
one displacement quotient and injectivity of the other quotient action. -/
theorem regularPairRelation_exact {W : Type*} [AddCommGroup W] [Module B W]
    (d e : Module.End B M) (π : M →ₗ[B] W) (s : Module.End B W)
    (hcomm : Commute d e) (hd : Function.Injective d)
    (hexact : LinearMap.range d=LinearMap.ker π)
    (he : π.comp e=s.comp π) (hs : Function.Injective s) :
    LinearMap.range (regularPairRelation d e)=
      LinearMap.ker (regularPairDifferential d e) := by
  have hπd (v : M) : π (d v)=0 := by
    have hv : d v ∈ LinearMap.ker π := by rw [←hexact]; exact ⟨v,rfl⟩
    exact hv
  have hde (v : M) : d (e v)=e (d v) := DFunLike.congr_fun hcomm.eq v
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    change d (-e w)+e (d w)=0
    rw [map_neg,hde]
    exact neg_add_cancel _
  · intro hv
    have hv0 : d v.1+e v.2=0 := hv
    have hπ := congrArg π hv0
    have heq (w : M) : π (e w)=s (π w) := DFunLike.congr_fun he w
    rw [map_add,hπd,heq,map_zero,zero_add] at hπ
    have hvπ : π v.2=0 := hs (hπ.trans s.map_zero.symm)
    have hvr : v.2 ∈ LinearMap.range d := by rw [hexact]; exact hvπ
    obtain ⟨w,hw⟩ := hvr
    refine ⟨w,Prod.ext ?_ hw⟩
    have hp : d (v.1+e w)=0 := by
      rw [map_add,hde,hw]
      exact hv0
    have hp0 : v.1+e w=0 := hd (hp.trans d.map_zero.symm)
    change -e w=v.1
    exact (eq_neg_of_add_eq_zero_left hp0).symm

theorem regularPairRelation_injective (d e : Module.End B M)
    (hd : Function.Injective d) : Function.Injective (regularPairRelation d e) := by
  intro v w h
  exact hd (congrArg Prod.snd h)

/-- The augmentation kernel is derived, not an assumed dimension input. -/
theorem regularPairDifferential_exact {W U : Type*}
    [AddCommGroup W] [Module B W] [AddCommGroup U] [Module B U]
    (d e : Module.End B M) (π : M →ₗ[B] W) (s : Module.End B W)
    (ε : W →ₗ[B] U) (hπ : Function.Surjective π)
    (hd : LinearMap.range d=LinearMap.ker π)
    (he : π.comp e=s.comp π) (hε : LinearMap.range s=LinearMap.ker ε) :
    LinearMap.range (regularPairDifferential d e)=LinearMap.ker (ε.comp π) := by
  have hπd (v : M) : π (d v)=0 := by
    have hv : d v ∈ LinearMap.ker π := by rw [←hd]; exact ⟨v,rfl⟩
    exact hv
  have hεs (w : W) : ε (s w)=0 := by
    have hw : s w ∈ LinearMap.ker ε := by rw [←hε]; exact ⟨w,rfl⟩
    exact hw
  have heq (v : M) : π (e v)=s (π v) := DFunLike.congr_fun he v
  ext v
  constructor
  · rintro ⟨⟨p,q⟩,rfl⟩
    change ε (π (d p+e q))=0
    rw [map_add,hπd,zero_add,heq,hεs]
  · intro hv
    have hvε : π v ∈ LinearMap.range s := by rw [hε]; exact hv
    obtain ⟨w,hw⟩ := hvε
    obtain ⟨q,hq⟩ := hπ w
    have hvπ : v-e q ∈ LinearMap.range d := by
      rw [hd]
      change π (v-e q)=0
      rw [map_sub,heq,hq,hw,sub_self]
    obtain ⟨p,hp⟩ := hvπ
    exact ⟨(p,q),by change d p+e q=v; rw [hp,sub_add_cancel]⟩

section TwoVariables

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Module K[X] V] [IsScalarTower K K[X] V]

abbrev TwoVariableFreeSpace (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] := PolynomialModule K[X] (PolynomialModule K V)

def twoVariableDifferential (ψ : Module.End K[X] V) :
    (TwoVariableFreeSpace K V × TwoVariableFreeSpace K V) →ₗ[K[X][X]]
      TwoVariableFreeSpace K V :=
  regularPairDifferential
    (polynomialMap (polynomialDifference (polynomialCoordinateOperator (B:=K) (M:=V))))
    (polynomialDifference (polynomialOperatorLift (ψ.restrictScalars K)))

def twoVariableAugmentation (ψ : Module.End K[X] V) :
    TwoVariableFreeSpace K V →ₗ[K[X][X]] Module.AEval' ψ :=
  (polynomialOperatorAugmentation ψ).comp
    (polynomialMap (polynomialAugmentation (B:=K) (M:=V)))

omit [Module K[X] V] [IsScalarTower K K[X] V] in
theorem twoVariableFreeSpace_free :
    Module.Free K[X][X] (TwoVariableFreeSpace K V) := by
  letI : Module.Free K[X] (PolynomialModule K V) := polynomialModule_free
  exact polynomialModule_free

omit [Module K[X] V] [IsScalarTower K K[X] V] in
theorem twoVariableFreeSpace_finite [Module.Finite K V] :
    Module.Finite K[X][X] (TwoVariableFreeSpace K V) := by
  letI : Module.Finite K[X] (PolynomialModule K V) := polynomialModule_finite
  exact polynomialModule_finite

/-- All exactness and syzygy-projectivity assertions for the actual
two-variable operator resolution. No unknown kernel rank is an input. -/
theorem twoVariableResolution_exact (ψ : Module.End K[X] V) :
    Function.Surjective (twoVariableAugmentation ψ) ∧
    LinearMap.range (twoVariableDifferential ψ)=
      LinearMap.ker (twoVariableAugmentation ψ) ∧
    Module.Projective K[X][X] (LinearMap.ker (twoVariableDifferential ψ)) := by
  let A := K[X]
  let P := PolynomialModule K V
  let φ : Module.End K V := polynomialCoordinateOperator (B:=K) (M:=V)
  let d₀ : Module.End A P := polynomialDifference φ
  let e₀ : Module.End A P := polynomialOperatorLift (ψ.restrictScalars K)
  let π₀ : P →ₗ[A] V := polynomialAugmentation (B:=K) (M:=V)
  let d := polynomialMap d₀
  let e := polynomialDifference e₀
  let π := polynomialMap π₀
  let s := polynomialDifference ψ
  let ε := polynomialOperatorAugmentation ψ
  have hd₀ : Function.Injective d₀ := polynomialDifference_injective φ
  have hπ₀ : Function.Surjective π₀ := polynomialAugmentation_surjective
  have hδ₀ : LinearMap.range d₀=LinearMap.ker π₀ := polynomialAugmentation_exact
  have hnat₀ : π₀.comp e₀=ψ.comp π₀ := polynomialAugmentation_natural ψ
  have hψφ : (ψ.restrictScalars K).comp φ=φ.comp (ψ.restrictScalars K) := by
    apply LinearMap.ext
    intro v
    change ψ ((X : K[X]) • v)=(X : K[X]) • ψ v
    exact ψ.map_smul X v
  have hd₀e₀ : d₀.comp e₀=e₀.comp d₀ :=
    (polynomialDifference_natural φ φ (ψ.restrictScalars K) hψφ).symm
  have hde : Commute d e :=
    polynomialDifference_natural e₀ e₀ d₀ hd₀e₀
  have hd : Function.Injective d := polynomialMap_injective d₀ hd₀
  have hπ : Function.Surjective π := polynomialMap_surjective π₀ hπ₀
  have hδ : LinearMap.range d=LinearMap.ker π := polynomialMap_exact d₀ π₀ hδ₀
  have hnat : π.comp e=s.comp π := polynomialDifference_natural e₀ ψ π₀ hnat₀
  have hs : Function.Injective s := polynomialDifference_injective ψ
  have hε : LinearMap.range s=LinearMap.ker ε := polynomialOperatorAugmentation_exact ψ
  have haug : Function.Surjective (ε.comp π) :=
    (polynomialOperatorAugmentation_surjective ψ).comp hπ
  have hexact : LinearMap.range (regularPairDifferential d e)=
      LinearMap.ker (ε.comp π) :=
    regularPairDifferential_exact d e π s ε hπ hδ hnat hε
  have hrel : LinearMap.range (regularPairRelation d e)=
      LinearMap.ker (regularPairDifferential d e) :=
    regularPairRelation_exact d e π s hde hd hδ hnat hs
  have hrelzero : (regularPairDifferential d e).comp (regularPairRelation d e)=0 := by
    apply LinearMap.ext
    intro v
    have hv : regularPairRelation d e v ∈ LinearMap.ker (regularPairDifferential d e) := by
      rw [←hrel]
      exact ⟨v,rfl⟩
    exact hv
  have hrelsurj := syzygyMap_surjective (regularPairDifferential d e)
    (regularPairRelation d e) hrelzero hrel
  have hrelinj : Function.Injective (syzygyMap (regularPairDifferential d e)
      (regularPairRelation d e) hrelzero) := by
    intro v w h
    exact regularPairRelation_injective d e hd (congrArg Subtype.val h)
  let eqv := LinearEquiv.ofBijective
    (syzygyMap (regularPairDifferential d e) (regularPairRelation d e) hrelzero)
    ⟨hrelinj,hrelsurj⟩
  letI : Module.Free K[X][X] (TwoVariableFreeSpace K V) := twoVariableFreeSpace_free
  have hproj : Module.Projective K[X][X] (LinearMap.ker (regularPairDifferential d e)) :=
    Module.Projective.of_equiv' eqv
  exact ⟨haug,hexact,hproj⟩

/-- A full two-variable syzygy theorem, with an existing scalar action
on the target. It is derived from the actual coordinate resolution above. -/
theorem projective_second_syzygy_two_variable
    [Module K[X][X] V] [IsScalarTower K[X] K[X][X] V]
    {P₀ P₁ : Type*} [AddCommGroup P₀] [Module K[X][X] P₀]
    [AddCommGroup P₁] [Module K[X][X] P₁]
    [Module.Projective K[X][X] P₀] [Module.Projective K[X][X] P₁]
    (f₀ : P₀ →ₗ[K[X][X]] V) (f₁ : P₁ →ₗ[K[X][X]] P₀)
    (hf₀ : Function.Surjective f₀) (hfzero : f₀.comp f₁=0)
    (hfexact : LinearMap.range f₁=LinearMap.ker f₀) :
    Module.Projective K[X][X] (LinearMap.ker f₁) := by
  let ψ := polynomialCoordinateOperator (B:=K[X]) (M:=V)
  let q := polynomialCoordinateEquiv (B:=K[X]) (M:=V)
  let g₀ := q.toLinearMap.comp (twoVariableAugmentation ψ)
  let g₁ := twoVariableDifferential ψ
  obtain ⟨hsurj,hexact,hproj⟩ := twoVariableResolution_exact ψ
  letI : Module.Free K[X][X] (TwoVariableFreeSpace K V) := twoVariableFreeSpace_free
  letI : Module.Projective K[X][X] (LinearMap.ker g₁) := hproj
  have hg₀ : Function.Surjective g₀ := q.surjective.comp hsurj
  have hgexact : LinearMap.range g₁=LinearMap.ker g₀ := by
    rw [LinearEquiv.ker_comp]
    exact hexact
  have hgzero : g₀.comp g₁=0 := by
    apply LinearMap.ext
    intro v
    have hv : g₁ v ∈ LinearMap.ker g₀ := by rw [←hgexact]; exact ⟨v,rfl⟩
    exact hv
  exact projective_second_syzygy f₀ f₁ g₀ g₁ hf₀ hg₀ hfzero hgzero hfexact hgexact

end TwoVariables

end Gerstenhaber.DP2.LinearRow
