import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CoefficientAtomSupport
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.ImplicitReplay
import Hilbert16.Retest.PrefixSupport
/-! # Vanishing of finite implicit corrections with zero positive tensors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {q : ℕ}

/-- A symbolic replay is zero at every output when each original
positive seed tensor evaluates to zero. The ordinary inverse and all
zero-seed higher derivatives can be arbitrary. -/
theorem owningPolynomialReplay_eval_zeroTensors (S : PositiveImplicitSeeds 1)
    (v : OwningTaylorAtom q → ℂ)
    (zero : ∀ a, owningExponent a ∈ S.support → ∀ h color i, v (.tensor a h color i) = 0) :
    ∀ d g i, MvPolynomial.eval v (owningPolynomialReplay S d g i) = 0 := by
  intro d
  induction d with
  | zero => intro g i; simp [owningPolynomialReplay]
  | succ d ih =>
    intro g i
    rw [owningPolynomialReplay,owningPolynomialStep]
    simp only [map_sum,map_neg,map_mul,map_prod,MvPolynomial.eval_X]
    apply Finset.sum_eq_zero
    intro p hp
    have mem : p ∈ positiveImplicitFiber S g := by simpa only [Set.Finite.mem_toFinset] using hp
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro row _
    suffices inner : (∑ color : Fin p.2.length → Fin q,
        v (.tensor (ofLex p.1).1 p.2.length color row) *
          ∏ t, MvPolynomial.eval v (owningPolynomialReplay S d (p.2.get t) (color t))) = 0 by
      rw [inner,mul_zero]
    apply Finset.sum_eq_zero
    intro color _
    by_cases seed : p.1 = 0
    · have length : 2 ≤ p.2.length := mem.2.resolve_left (by simp [seed])
      let t : Fin p.2.length := ⟨0,by omega⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (ih (p.2.get t) (color t)),mul_zero]
    · have old : p.1 ∈ S.support := (Set.mem_insert_iff.mp mem.1.1).resolve_left seed
      have h : owningExponent (ofLex p.1).1 ∈ S.support := by rwa [owningExponent_head]
      rw [zero _ h,zero_mul]

/-- The selected support-dependent polynomial likewise vanishes when
all of its original positive tensors are zero. -/
theorem owningCoefficientPolynomial_eval_zeroTensors (S : PositiveImplicitSeeds 1)
    (v : OwningTaylorAtom q → ℂ)
    (zero : ∀ a, owningExponent a ∈ S.support → ∀ h color i, v (.tensor a h color i) = 0)
    (g : Retest.FlagExponent 1) (i : Fin q) : MvPolynomial.eval v (owningCoefficientPolynomial S g i) = 0 :=
  owningPolynomialReplay_eval_zeroTensors S v zero _ g i

private theorem unknown_zero (word : List (Fin q)) :
    unknownWirtingerJet word (0 : ComplexSpace q → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    funext x
    simp only [unknownWirtingerJet,ih,fderiv_zero,ContinuousLinearMap.zero_apply,mul_zero,sub_zero,Pi.zero_apply]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {sign : Bool} {j : Fin m} {a : ℝ}

/-- The actual correction window vanishes if every requested positive
raw equation coefficient vanishes as an independent unknown germ. -/
theorem OwningCoefficientWindow.value_zero_of_seed_germs
    (R : OwningCoefficientWindow P sign j a) {y : ComplexSpace (n+k)} {x : ComplexSpace q}
    (room : (y,x) ∈ R.room)
    (zero : ∀ v, owningExponent v ∈ (fullOwningSeeds P sign j).support → owningExponent v ≤ owningExponent a →
      ∀ i, (fun u => R.child v (y,u) i) =ᶠ[𝓝 x] (0 : ComplexSpace q → ℂ)) (i : Fin q) :
    R.value i (y,x) = 0 := by
  let S := fullOwningSeeds P sign j
  let g := owningExponent a
  let v : OwningTaylorAtom q → ℂ := fun t => if t.AllowedAt S g then R.atom t (y,x) else 0
  have tensors (r : ℝ) (hr : owningExponent r ∈ S.support) (h : ℕ) (color : Fin h → Fin q) (row : Fin q) :
      v (.tensor r h color row) = 0 := by
    by_cases small : owningExponent r ≤ g
    · have allowed : (OwningTaylorAtom.tensor r h color row).AllowedAt S g := ⟨Or.inr hr,small⟩
      simp only [v,if_pos allowed]
      rw [R.tensor _ _ _ _ _ room,
        (unknownWirtingerJet_eventuallyEq (zero r hr small row) (List.ofFn color)).self_of_nhds,unknown_zero]
      simp
    · simp only [v,OwningTaylorAtom.AllowedAt,small,and_false,if_false]
  have evalEq : R.value i (y,x) = MvPolynomial.eval v (owningCoefficientPolynomial S g i) := by
    unfold OwningCoefficientWindow.value
    apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
    intro t ht _
    exact (if_pos (owningCoefficientPolynomial_allowed S g i t ht)).symm
  rw [evalEq]
  exact owningCoefficientPolynomial_eval_zeroTensors S v tensors g i

#print axioms owningPolynomialReplay_eval_zeroTensors
#print axioms owningCoefficientPolynomial_eval_zeroTensors
#print axioms OwningCoefficientWindow.value_zero_of_seed_germs

end Hilbert16.Blueprint
