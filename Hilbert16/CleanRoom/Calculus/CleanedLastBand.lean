import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.ExactZeroPrefix
import Hilbert16.CleanRoom.Calculus.TerminalNegativeJet
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.FormalArray
/-! # The deleted children at the last band

At the last band the children of the zero prefix are terminal labels. In a positive packet the coefficient of a child
with negative exponent is a zero germ, so on a family whose ordinary room lies in the coefficient domains of these
children every jet of their raws vanishes wherever they are evaluated. The transition of a family with differentiated
bounds evaluates them on its whole admitted fringe. So at the last band the zero-subtree decay of the deleted children
holds with the constant zero at every rate, and the cleaned transition holds with the constant and the threshold of the
bounds, with no angle condition.
Source: `04-calculus.tex:95–109,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- An atom of a summand is an atom of the sum. -/
theorem mem_atoms_sum {fs : List (Blueprint.PacketFormula C)} {f : Blueprint.PacketFormula C} (hf : f ∈ fs)
    {x : Blueprint.PacketAtom C} (hx : x ∈ f.atoms) : x ∈ (Blueprint.PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => simp at hf
  | cons g gs ih =>
    show x ∈ (Blueprint.PacketFormula.add g (Blueprint.PacketFormula.sum gs)).atoms
    rcases List.mem_cons.mp hf with rfl | h
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (ih h)

/-- The raw of a retained child is an atom of the transition. -/
theorem mem_atoms_transition_child (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) {a : ℝ}
    (ha : a ∈ terms) :
    Blueprint.PacketAtom.raw sign (PacketLabel.child j α a) ∈
      (Blueprint.PacketFormula.transition (C := C) sign j α terms).atoms := by
  unfold Blueprint.PacketFormula.transition Blueprint.PacketFormula.sub Blueprint.PacketFormula.neg
  exact List.mem_append_right _ (List.mem_append_right _ (mem_atoms_sum (List.mem_map.mpr ⟨a, ha, rfl⟩)
    (List.mem_append_right _ (List.mem_singleton_self _))))

/-- Jets of functions which agree near a point agree near it. -/
theorem complexIndependentJet_eventuallyEq_nhds {d : ℕ} {f g : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons s rest ih =>
    obtain ⟨j, im⟩ := s
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    simp only [complexIndependentJet]
    rw [hy.fderiv_eq]

section Last

variable {d : ℕ} {F' : FlagSignature (d + 1) k} {C' : PacketCore Tag F' n b}

/-- At the last band, every jet of a negative child of the zero prefix vanishes wherever it is evaluated, on a test
whose ordinary room lies in the coefficient domain of that child. -/
theorem terminalNegativeChild_rawJet_eq_zero (positive : C'.tree.array.IsPositive) {R : PacketRequest (d + 1) n k b}
    {T : PacketTest F' n b R} (E : PacketEvaluation C' T) (sign : Bool) {a : ℝ} (negative : a < 0)
    (fits : R.ordinary.larger ⊆ (C'.coefficient sign (Fin.snoc (0 : Space d) a)).domain) {z : ℂ}
    (inside : z ∈ (T.geometry.room sign (Fin.last d)).fringe)
    (domain : z ∈ E.domain sign (PacketLabel.child (Fin.last d) 0 a)) (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign (PacketLabel.child (Fin.last d) 0 a)).jet word z = 0 := by
  obtain ⟨W, r, -, zW, -, rep⟩ := (E.raw sign (PacketLabel.child (Fin.last d) 0 a)).locally_represented z domain
  obtain ⟨hdom, hjet⟩ := rep z ⟨zW, domain⟩
  rw [hjet word]
  let g := C'.raw sign (PacketLabel.child (Fin.last d) 0 a)
  let projection : ComplexSpace (n + k) → ComplexSpace n := fun x j => x (Fin.castAdd k j)
  let U := g.domain r ∩ projection ⁻¹' R.ordinary.larger
  have openU : IsOpen U :=
    (g.domain_open r).inter (R.ordinary.larger_open.preimage
      (continuous_pi fun j => continuous_apply (Fin.castAdd k j)))
  have hit : T.input z ∈ U := by
    refine ⟨hdom, ?_⟩
    simpa only [projection, mem_preimage, PacketTest.input, Fin.append_left] using
      (T.room_ordinary_range inside.1).2
  have same : g.value r =ᶠ[𝓝 (T.input z)] (fun _ => 0) := by
    filter_upwards [openU.mem_nhds hit] with x hx
    exact terminalNegativeChild_value_eq_zero positive sign negative R.ordinary fits r hx.1 hx.2
  rw [(complexIndependentJet_eventuallyEq_nhds same word).eq_of_nhds, complexIndependentJet_zero_function]

variable {R : PacketRequest (d + 1) n k b} {ι : Type} {A : ControlledPacketTests F' b R ι}
  {E : ∀ i, PacketEvaluation C' (A.test i)}

/-- **The zero-subtree decay at the last band**: on a family with differentiated bounds whose ordinary room lies in the
coefficient domains of the negative terms of the truncation at the zero prefix of the last band, the deleted children of a zero-prefix
transition at the last band have zero jets on the admitted fringe, so their decay holds with the constant zero at
every rate. -/
theorem zeroSubtreeChildDecay_last (positive : C'.tree.array.IsPositive) (B : DifferentiatedPacketBounds A E)
    {t : TransitionRequest (d + 1)} (ht : t ∈ R.transitions) (last : t.band = Fin.last d) (zero : t.prefixValues = 0)
    (fits : ∀ a ∈ (B.transition t ht).truncation.terms, a < 0 →
      R.ordinary.larger ⊆ (C'.coefficient t.sign (Fin.snoc (0 : Space d) a)).domain)
    (c₀ : ℝ) : ZeroSubtreeChildDecay A E t (B.transition t ht).truncation.terms c₀ 0 B.threshold := by
  intro i z hz a ha hneg u _
  have hdom : z ∈ (E i).domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
    ((B.transition t ht).evaluation i).atom_domains _
      (mem_atoms_transition_child t.sign t.band t.prefixValues _ (Finset.mem_toList.mpr ha)) hz
  have hfringe : z ∈ ((A.test i).geometry.room t.sign t.band).fringe := hz.1
  rw [zero_mul, norm_le_zero_iff]
  obtain ⟨sign, band, α, budget⟩ := t
  change band = Fin.last d at last
  subst last
  change α = 0 at zero
  subst zero
  exact terminalNegativeChild_rawJet_eq_zero positive (E i) sign hneg (fits a ha hneg) hfringe hdom u

/-- **The cleaned transition at the last band** holds with the constant and the threshold of the bounds. -/
theorem cleanedTransition_last (positive : C'.tree.array.IsPositive) (B : DifferentiatedPacketBounds A E)
    {t : TransitionRequest (d + 1)} (ht : t ∈ R.transitions) (last : t.band = Fin.last d) (zero : t.prefixValues = 0)
    (fits : ∀ a ∈ (B.transition t ht).truncation.terms, a < 0 →
      R.ordinary.larger ⊆ (C'.coefficient t.sign (Fin.snoc (0 : Space d) a)).domain) :
    CleanedTransition A E t (B.transition t ht).truncation.terms B.constant B.threshold := by
  intro i z hz word hword
  have decay := zeroSubtreeChildDecay_last positive B ht last zero fits 1 i z hz
  rw [transitionRemainderJet_filter_nonneg]
  have hzero : ∑ a ∈ (B.transition t ht).truncation.terms.filter (· < 0),
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band a qp.1 z *
          ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z).sum = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨haT, hneg⟩ := Finset.mem_filter.mp ha
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hx
    have hjet : ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet qp.2 z = 0 := by
      have h := decay a haT hneg qp.2 (R.derivatives_sublist word hword qp.2 (wordSplits_sublist word qp hqp).2)
      rw [zero_mul, norm_le_zero_iff] at h
      exact h
    rw [hjet, mul_zero]
  rw [hzero, add_zero]
  obtain ⟨fringe, back, ready⟩ := hz
  exact SourceAlgebra.uniformTransition_remainder_estimate (B.transition t ht) i word hword fringe ⟨back, ready⟩

end Last

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.mem_atoms_sum
#print axioms Hilbert16.CleanRoom.Cleanup.mem_atoms_transition_child
#print axioms Hilbert16.CleanRoom.Cleanup.complexIndependentJet_eventuallyEq_nhds
#print axioms Hilbert16.CleanRoom.Cleanup.terminalNegativeChild_rawJet_eq_zero
#print axioms Hilbert16.CleanRoom.Cleanup.zeroSubtreeChildDecay_last
#print axioms Hilbert16.CleanRoom.Cleanup.cleanedTransition_last
