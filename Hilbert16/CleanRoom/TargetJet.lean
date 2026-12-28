import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceTransitions
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaAtoms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Independent jets on a restricted set of transition targets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {t : PacketTest F n b R}
  {E : PacketEvaluation C t}

theorem transition_target_atoms (u : TransitionRequest m) (S : Finset ℝ) (a : PacketAtom C) :
    a ∈ (Hilbert16.Blueprint.PacketFormula.transition u.sign u.band u.prefixValues S.toList).atoms ↔
      a = .raw u.sign ⟨u.band.castSucc,u.prefixValues⟩ ∨
      ∃ c ∈ S, a = .logarithm u.sign u.band u.band ∨
        a = .raw u.sign (PacketLabel.child u.band u.prefixValues c) := by
  simp [Hilbert16.Blueprint.PacketFormula.transition,Hilbert16.Blueprint.PacketFormula.sub,
    Hilbert16.Blueprint.PacketFormula.neg,Hilbert16.Blueprint.PacketFormula.atoms,
    Hilbert16.Blueprint.PacketFormula.mem_atoms_sum]

/-- At each original target the formula evaluation itself
provides all the required domains. The target need not lie
in the fringe of a later response.
Source: `04-calculus.tex:46–77,95–109,141–173,494–537`. -/
theorem target_jet (u : TransitionRequest m) (S : Finset ℝ) {D : Set ℂ}
    (V : FormulaEvaluation E (Hilbert16.Blueprint.PacketFormula.transition
      u.sign u.band u.prefixValues S.toList) D)
    (w : List (ComplexDerivativeSlot (n+k))) {z : ℂ} (hz : z ∈ D) :
    V.jet w z = transitionRemainderJet E u S w z := by
  let f : Hilbert16.Blueprint.PacketFormula C :=
    Hilbert16.Blueprint.PacketFormula.transition u.sign u.band u.prefixValues S.toList
  obtain ⟨W,v,op,mem,rep,_,jets⟩ := V.local_formula z hz
  let parent : PacketAtom C := .raw u.sign ⟨u.band.castSucc,u.prefixValues⟩
  let log : PacketAtom C := .logarithm u.sign u.band u.band
  let child : ℝ → PacketAtom C := fun a => .raw u.sign (PacketLabel.child u.band u.prefixValues a)
  let weight := fun (a : ℝ) x => Complex.exp (-(a : ℂ) * Complex.exp (v log x))
  let term := fun (a : ℝ) x => weight a x * v (child a) x
  have hp : parent ∈ f.atoms := (transition_target_atoms u S _).mpr (Or.inl rfl)
  obtain ⟨smooth,jet⟩ := atom_jet E op mem parent (V.atom_domains parent hp hz) _ (rep parent hp)
  have terms (a : ℝ) (ha : a ∈ S) :
      ContDiffOn ℝ (⊤ : ℕ∞) (term a) W ∧
      complexIndependentJet w (term a) (t.input z) =
        weightedRawChildJet E u.sign u.band u.prefixValues a w z := by
    have hl : log ∈ f.atoms := (transition_target_atoms u S _).mpr (.inr ⟨a,ha,.inl rfl⟩)
    have hc : child a ∈ f.atoms := (transition_target_atoms u S _).mpr (.inr ⟨a,ha,.inr rfl⟩)
    obtain ⟨sc,jc⟩ := atom_jet E op mem (child a)
      (V.atom_domains _ hc hz) (v (child a)) (rep _ hc)
    have weightJet := atom_weight E op mem u.sign u.band a
      (V.atom_domains log hl hz) (v log) (rep _ hl)
    have sw : ContDiffOn ℝ (⊤ : ℕ∞) (weight a) W := weightJet.1
    refine ⟨sw.mul sc,?_⟩
    rw [show term a = fun x => weight a x * v (child a) x from rfl,
      complexIndependentJet_mul_all_explicit w _ _ W op
        (smooth_jets_differentiable _ _ op sw)
        (smooth_jets_differentiable _ _ op sc) _ mem]
    unfold weightedRawChildJet
    apply list_sum_congr
    intro q _
    rw [jc]
    exact congrArg (· * _) (weightJet.2 q.1)
  have eq : f.eval v = fun x => v parent x - ∑ a ∈ S, term a x := by
    funext x
    unfold f
    rw [transition_eval_eq,Finset.sum_map_toList]
  rw [jets w]
  change complexIndependentJet w (f.eval v) _ = _
  rw [eq,remainder_jet_expand _ S term w W op (smooth_jets_differentiable _ _ op smooth)
    (fun a ha => smooth_jets_differentiable _ _ op (terms a ha).1) _ mem,jet]
  exact congrArg (fun y => (parent.evaluation E).jet w z - y)
    (Finset.sum_congr rfl fun a ha => (terms a ha).2)

#print axioms transition_target_atoms
#print axioms target_jet

end Hilbert16.CleanRoom.Calculation
