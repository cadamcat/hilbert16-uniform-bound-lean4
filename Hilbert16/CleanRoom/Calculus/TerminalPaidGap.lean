import Hilbert16.AnalyticOperations.ComplexCoefficientIdentity.Neighborhoods
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedZeroPrefixFamily
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.PaidAdjacentGap
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The terminal gap on the actual paid fringe -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Positivity identifies the signed exponent-zero germs of the actual
datum. Source: `03-separation.tex:1288–1299`, `04-calculus.tex:569–586`. -/
theorem positiveZeroCoefficients_equal (D : PacketData C) (positive : C.tree.array.IsPositive) :
    (C.tree.array true).coeff 0 = (C.tree.array false).coeff 0 := by
  by_cases zero : ∀ sign, (C.tree.array sign).coeff 0 = 0
  · rw [zero true, zero false]
  · push Not at zero
    obtain ⟨sign, hsign⟩ := zero
    have nonzero : ¬ C.tree.array.IsZero := fun h => hsign (h sign 0)
    obtain ⟨ν, ⟨s, hs⟩, earlier, eq, _⟩ := realLeadingSeparation D nonzero
    have nonnegative : ¬ ν < 0 := fun h => hs (positive s ν h)
    have nonpositive : ¬ 0 < ν := fun h => hsign (earlier sign 0 h)
    have atZero : ν = 0 := le_antisymm (le_of_not_gt nonpositive) (le_of_not_gt nonnegative)
    simpa only [atZero] using eq

/-- The selected positive datum gives one ordinary holomorphic room
where its two actual zero-coefficient representatives agree.
Source: `04-calculus.tex:569–586,636–647`. -/
theorem positiveZeroCoefficients_room (D : PacketData C) (positive : C.tree.array.IsPositive) :
    ∃ r : ℝ, 0 < r ∧ ∀ sign,
      ball (fun l => (b l : ℂ)) r ⊆ (C.coefficient sign 0).domain ∧
      EqOn (C.coefficient sign 0).value (C.coefficient true 0).value (ball (fun l => (b l : ℂ)) r) := by
  have eq :
      (C.tree.array false).coeff (exponentOfCoordinates m 0) =
        (C.tree.array true).coeff (exponentOfCoordinates m 0) := by
    simpa only [exponentOfCoordinates_zero] using (positiveZeroCoefficients_equal D positive).symm
  obtain ⟨r, hr, room, equals⟩ :=
    ordinaryCoefficients_equal_complex_near (C.coefficient false 0) (C.coefficient true 0) eq
  refine ⟨r, hr, ?_⟩
  intro sign
  cases sign
  · exact ⟨room.trans inter_subset_left, equals⟩
  · exact ⟨room.trans inter_subset_right, fun _ _ => rfl⟩

/-- At every paid terminal sample, the jet is the jet of the original
ordinary coefficient with its free inputs held independent.
Source: `04-calculus.tex:101–109,245–277,1068–1087`. -/
theorem paidTerminalJet {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (ν : Space m) {z : ℂ}
    (paid : z ∈ E.domain sign (PacketLabel.leaf m ν))
    (ordinary : T.ordinary.value z ∈ (C.coefficient sign ν).domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ((E.raw sign (PacketLabel.leaf m ν)).jet word z) =
      complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient sign ν).value) (T.input z) := by
  obtain ⟨r, jets⟩ := (E.raw sign (PacketLabel.leaf m ν)).sample_representative paid
  let f := C.raw sign (PacketLabel.leaf m ν)
  let U := (ordinaryProjectionCLM n k) ⁻¹' (C.coefficient sign ν).domain
  have inside : T.input z ∈ U := by
    change ordinaryProjection (T.input z) ∈ (C.coefficient sign ν).domain
    have same : ordinaryProjection (T.input z) = T.ordinary.value z := by
      funext i
      simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
    rwa [same]
  have inU : ∀ᶠ x in 𝓝 (T.input z), x ∈ U :=
    ((C.coefficient sign ν).domain_open.preimage (ordinaryProjectionCLM n k).continuous).mem_nhds inside
  have inRaw : ∀ᶠ x in 𝓝 (T.input z), x ∈ f.domain r.representative :=
    (f.domain_open r.representative).mem_nhds r.contains
  have same : f.value r.representative =ᶠ[𝓝 (T.input z)]
      ordinaryCoefficientExtension (C.coefficient sign ν).value := by
    filter_upwards [inRaw, inU] with x raw coeff
    exact C.terminal_identity sign ν r.representative x raw coeff
  exact (jets word).trans ((complexIndependentJet_eventuallyEq same word).self_of_nhds)

variable {d : ℕ} {G : FlagSignature (d + 1) k}
  {K : PacketCore Tag G n b} {Q : PacketRequest (d + 1) n k b}
  {ι : Type} (P : PlannedPacketRequest K Q)
  {A : ControlledPacketTests G b P.working ι} {E : ∀ i, PacketEvaluation K (A.test i)}

/-- On the terminal fringe, ordinary coefficient compactness pays all
positive child jets. The resulting adjacent bound uses the terminal
coefficient of the actual zero child and the selected cleaned response.
Source: `04-calculus.tex:494–537,569–586`. -/
theorem terminalAdjacent_of_compactCoefficients
    (B : DifferentiatedPacketBounds A E) (Z : CleanedZeroPrefixFamily P A E)
    (sign : Bool)
    (transition : (⟨sign, Fin.last d, 0, 1⟩ : TransitionRequest (d + 1)) ∈ P.working.transitions)
    (paid : ∀ i, ((A.test i).geometry.room sign (Fin.last d)).fringe ⊆
      (E i).domain sign (PacketLabel.child (Fin.last d) 0 0))
    (room : ∀ a ∈ (P.truncation ⟨sign, Fin.last d, 0, 1⟩ transition).terms,
      closure P.working.ordinary.larger ⊆ (K.coefficient sign (Fin.snoc 0 a)).domain)
    (zeroRoom : P.working.ordinary.larger ⊆ (K.coefficient sign 0).domain)
    (same : EqOn (K.coefficient sign 0).value (K.coefficient true 0).value P.working.ordinary.larger)
    {p : ℝ} (positive : 0 < p) (small : p ≤ 1)
    (gap : ∀ a ∈ K.tree.children sign (Fin.last d) 0, 0 < a → 4 * p ≤ a) :
    ∃ M : ℝ, 0 < M ∧ ∃ far : RateThreshold (d + 1),
      (∀ expr ∈ far.comparisons, ∃ t ∈ A.threshold.comparisons, expr.1 = t.1) ∧
      ∀ word ∈ P.working.derivatives, ∀ i z, z ∈ ((A.test i).geometry.room sign (Fin.last d)).fringe →
        (A.test i).workingAnchor ≤ z.re → far.Ready (A.test i).path z.re →
        ‖((E i).raw sign ⟨(Fin.last d).castSucc, 0⟩).jet word z -
          nextZeroPrefixJet (E i) (K.coefficient true 0).value sign (Fin.last d) word z‖ ≤
          M * Real.exp (-p * (((A.test i).geometry.determination sign (Fin.last d)).scale (Fin.last d) z).re) := by
  classical
  let j := Fin.last d
  let t : TransitionRequest (d + 1) := ⟨sign, j, 0, 1⟩
  let terms := (P.truncation t transition).terms
  have leaf (a : ℝ) : PacketLabel.child j 0 a = PacketLabel.leaf (d + 1) (Fin.snoc 0 a) := rfl
  have zeroLeaf : PacketLabel.child j 0 0 = PacketLabel.leaf (d + 1) 0 := by
    rw [leaf]
    congr 1
    funext l
    exact Fin.lastCases (by simp) (fun u => by simp) l
  have zeroJet (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
      (hz : z ∈ ((A.test i).geometry.room sign j).fringe) :
      ((E i).raw sign (PacketLabel.child j 0 0)).jet word z =
        nextZeroPrefixJet (E i) (K.coefficient true 0).value sign j word z := by
    have ordinary := ((A.test i).room_ordinary_range hz.1).2
    have paidZero := paid i hz
    rw [zeroLeaf] at paidZero ⊢
    rw [paidTerminalJet (E i) sign 0 paidZero (zeroRoom ordinary), nextZeroPrefixJet, dite_eq_right (by simp [j])]
    let U := (ordinaryProjectionCLM n k) ⁻¹' P.working.ordinary.larger
    have atInput : (A.test i).input z ∈ U := by simpa [U, ordinaryProjectionCLM, PacketTest.input,
      coordinateSelector_apply] using ordinary
    have near : ∀ᶠ x in 𝓝 ((A.test i).input z), x ∈ U :=
      (P.working.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous).mem_nhds atInput
    have germs : ordinaryCoefficientExtension (K.coefficient sign 0).value =ᶠ[𝓝 ((A.test i).input z)]
        ordinaryCoefficientExtension (K.coefficient true 0).value := near.mono fun _ hx => same hx
    exact (complexIndependentJet_eventuallyEq germs word).self_of_nhds
  let bound (a : ↥terms) (w : ↥P.working.derivatives) :=
    max 0 (ordinaryCoefficient_jet_bounded (k := k) (K.coefficient sign (Fin.snoc 0 a.val))
      P.working.ordinary.larger_compact_closure (room _ a.property) w.val).choose
  let M := 1 + ∑ a : ↥terms, ∑ w : ↥P.working.derivatives, bound a w
  have bound_le (a : ↥terms) (w : ↥P.working.derivatives) : bound a w ≤ M := by
    have row : bound a w ≤ ∑ v : ↥P.working.derivatives, bound a v :=
      Finset.single_le_sum (f := bound a) (fun v _ => le_max_left 0 _) (Finset.mem_univ w)
    have sum : (∑ v : ↥P.working.derivatives, bound a v) ≤
        ∑ s : ↥terms, ∑ v : ↥P.working.derivatives, bound s v :=
      Finset.single_le_sum (f := fun s => ∑ v : ↥P.working.derivatives, bound s v)
        (fun s _ => Finset.sum_nonneg fun v _ => le_max_left 0 _) (Finset.mem_univ a)
    exact (row.trans sum).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨N, hN, H, expr, decay⟩ :=
    adjacentGap_of_paid_child_growth P B Z (K.coefficient true 0).value sign j transition paid zeroJet
      positive small gap (fun _ _ => True) P.working.derivatives Subset.rfl P.working.derivatives_sublist
      Z.threshold Z.threshold_expressions (K := M) (by
        intro i a ha hapos w hw z hz _ anchor ready
        have inCut : a ∈ terms.filter (0 ≤ ·) := Finset.mem_filter.mpr ⟨ha, hapos.le⟩
        have atom : PacketAtom.raw sign (PacketLabel.child j 0 a) ∈
            (cleanedTransitionFormula K t terms).atoms := by
          change _ ∈ [_] ++ ([] ++ (PacketFormula.sum _).atoms)
          apply List.mem_append_right
          apply List.mem_append_right
          apply (formula_sum_atoms _ _).mpr
          exact ⟨_, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr inCut, rfl⟩,
            by simp [PacketFormula.atoms, t]⟩
        have atChild := (Z.transition i t transition rfl).atom_domains
          (PacketAtom.raw sign (PacketLabel.child j 0 a)) atom
          ⟨ hz, (sub_le_self _ P.working.backstep_nonnegative).trans anchor, ready⟩
        have place := ((A.test i).room_ordinary_range hz.1).2
        have within : ordinaryProjection ((A.test i).input z) ∈ closure P.working.ordinary.larger := by
          apply subset_closure
          change (fun l : Fin n => ((A.test i).input z) (Fin.castAdd k l)) ∈ _
          simpa only [PacketTest.input, Fin.append_left] using place
        have numeric := (ordinaryCoefficient_jet_bounded (k := k) (K.coefficient sign (Fin.snoc 0 a))
          P.working.ordinary.larger_compact_closure (room _ ha) w).choose_spec
            ((A.test i).input z) within
        rw [leaf] at atChild ⊢
        have exactJet := paidTerminalJet (E i) sign (Fin.snoc 0 a) atChild (room _ ha (subset_closure place)) w
        have estimate : ‖((E i).raw sign (PacketLabel.leaf (d + 1) (Fin.snoc 0 a))).jet w z‖ ≤ M := by
          rw [exactJet]
          exact numeric.trans ((le_max_right 0 _).trans (bound_le ⟨a, ha⟩ ⟨w, hw⟩))
        have phase := ((A.test i).geometry.scale_re_positive le_rfl hz.1).le
        exact (logPlusNorm_le_norm _).trans (estimate.trans
          (le_add_of_nonneg_left (mul_nonneg positive.le phase))))
  exact ⟨N, hN, H, expr, fun w hw i z hz anchor ready => decay w hw i z hz True.intro anchor ready⟩

#print axioms positiveZeroCoefficients_equal
#print axioms positiveZeroCoefficients_room
#print axioms paidTerminalJet
#print axioms terminalAdjacent_of_compactCoefficients

end Hilbert16.CleanRoom
