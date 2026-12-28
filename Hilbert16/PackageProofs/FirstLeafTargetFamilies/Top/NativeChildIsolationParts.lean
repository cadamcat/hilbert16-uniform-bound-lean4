import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.FormulaEvaluation
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildIsolationParts
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildPieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.EarlierCollarPlacement
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactPrefixFar
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeTestTransport
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
/-!
# Matching child isolations on an actual controlled successor

The common scalar estimate and the retained earlier collars apply to the
same successor that supplies the next selected coupling. Exact history
restriction gives the child records with that prescribed next prefix.
Source: 03-separation.tex:1065–1116,1211–1287,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Restrict one actual scalar isolation to its exact selected next prefixes.
The record's next prefix and both scalar constants remain the supplied ones. -/
theorem leaf_native_child_isolations_on_successor {R R₂ : PacketRequest m n k b}
    (ell : Space m) (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    {G₂ : CoupledFamily S₂.family S₂.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a)}
    (Q₂ : CoupledQuantitativeControl G₂) (P₂ : SelectedCoupledFamily D.pathSupply G₂)
    (exact₂ : S₂.Exact) (history₂ : ∀ q, (P₂.selected q).history = S₂.history q)
    (extension : LaterRequestExtension R R₂) (order₂ : 2 ≤ R₂.taylorOrder)
    (shift : ℝ) (hshift : 0 ≤ shift) (successor : S.Successor shift S₂)
    (kept : ExpressionsKept S.family S₂.family)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (paid : Finset ℝ) (covers : ∀ t ∈ earlierChildSet C p ell a, t ∈ paid)
    (R₁ : {t : ℝ // t ∈ paid} → PacketRequest m n k b)
    (S₁ : ∀ t, SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant (R₁ t))
    (H₁ : ∀ t : {t : ℝ // t ∈ paid}, CoupledFarThreshold G)
    (Z : ∀ (t : {t : ℝ // t ∈ paid}) q, EarlierChildUpgrade (P.selected q) t.val)
    (history : ∀ t q, (Z t q).contourHistory = (S₁ t).history q)
    (far : ∀ t q, (Z t q).far.threshold = (H₁ t).threshold)
    (gap : ∀ t q, 2 * (S₂.family.test q).geometry.epsilon p ≤ (S₁ t).controls.epsilon p)
    (rooms : ∀ t q sign j u, j ≤ p → ((Z t q).selected.geometry.room sign j).start < u →
      (((S₁ t).family.test q).geometry.room sign j).start < u →
      ((Z t q).selected.geometry.room sign j).good u = (((S₁ t).family.test q).geometry.room sign j).good u ∧
      ((Z t q).selected.geometry.room sign j).collarWidth u = (((S₁ t).family.test q).geometry.room sign j).collarWidth u ∧
      ((Z t q).selected.geometry.room sign j).side u = (((S₁ t).family.test q).geometry.room sign j).side u)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1)
    (isolation : ∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign p).collar →
      (S₂.family.test q).workingAnchor ≤ z.re → H.Ready (S₂.family.test q).path z.re →
      ‖Complex.exp ((a : ℂ) * ((S₂.family.test q).geometry.determination sign p).scale p z) *
          ((S₂.evaluation q).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
        ((S₂.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤
        K * Real.exp (-c * (S₂.family.test q).path.joinCost p z.re)) :
    let earlier : ∀ q, EarlierChildrenUpgraded (P.selected q) a :=
      fun q t ht => Z ⟨t, covers t ht⟩ q
    ∃ I : ∀ q, ChildIsolation (P.selected q) a (earlier q) hp,
      ∀ q, (I q).next = P₂.selected q ∧ (I q).constant = K ∧ (I q).precision = c := by
  classical
  dsimp only
  have place (t : {t : ℝ // t ∈ paid}) :=
    leaf_earlier_collar_placement S (S₁ t) S₂ P (H₁ t) (Z t) (history t) (far t)
      successor kept clock offset anchor order₂
      (fun q => by rw [(S₁ t).controls.epsilon_fixed]; exact gap t q) (rooms t)
  choose Hplace hHplace placement using place
  have each (q : ℕ) :
      ∃ I : ChildIsolation (P.selected q) a (fun t ht => Z ⟨t, covers t ht⟩ q) hp,
        I.next = P₂.selected q ∧ I.constant = K ∧ I.precision = c := by
    let next := P₂.selected q
    have rq := P₂.request q
    have tq := P₂.tests q
    have eq := leaf_exact_prefix_evaluation S₂ exact₂ next q (history₂ q)
    have paths := leaf_same_path_trans
      (leaf_same_path_trans (leaf_same_path_of_heq (P.request q) (P.tests q)) (successor q).1)
      (leaf_same_path_symm (leaf_same_path_of_heq rq tq))
    have lifts : (next.evaluation ()).lift = ((P.selected q).evaluation ()).lift :=
      (P₂.lifts q).trans ((successor q).2.2.1.trans (P.lifts q).symm)
    have ext : LaterRequestExtension (P.selected q).request next.request := by
      rw [P.request q, rq]
      exact extension
    have anchors : (P.selected q).test.workingAnchor ≤ next.test.workingAnchor := by
      rw [leaf_test_anchor_of_heq (P.request q) (P.tests q), leaf_test_anchor_of_heq rq tq,
        (successor q).2.1]
      linarith
    have joins : ∀ sign j, j < p →
        next.test.geometry.epsilon j = (P.selected q).test.geometry.epsilon j ∧
        ∀ u, (next.test.geometry.room sign j).start < u → ((P.selected q).test.geometry.room sign j).start < u →
          (next.test.geometry.room sign j).good u = ((P.selected q).test.geometry.room sign j).good u := by
      intro sign j hj
      rw [leaf_test_epsilon_of_heq rq tq, leaf_test_epsilon_of_heq (P.request q) (P.tests q),
        leaf_test_room_of_heq rq tq, leaf_test_room_of_heq (P.request q) (P.tests q)]
      apply And.imp_right (fun h => h.1) ((successor q).2.2.2 sign j ?_)
      rw [← P.request q]
      exact (P.selected q).control.retained_joins j hj
    have pair (sign : Bool) (z : ℂ)
        (hz : z ∈ next.test.admittedRegion next.coupled.bounds.threshold sign p .collar) :=
      Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_join_membership
        next.coupled.bounds.toUniformPacketBounds (Function.update ell p a) () sign p
        ⟨p.val + 1, hp⟩ rfl (next.control.raw_labels sign p (Nat.le_succ _))
        (next.control.raw_labels sign _ le_rfl) hz.1 hz.2
    let evaluation (sign : Bool) : FormulaEvaluation (next.evaluation ())
        (childIsolationFormula C sign p ell a)
        (next.test.admittedRegion next.coupled.bounds.threshold sign p .collar) :=
      childIsolationFormulaEvaluation (next.evaluation ()) sign p ell a
        (fun _ hz => hz.1.1)
        (fun z hz => by
          have h := (pair sign z hz).1.2
          rwa [leaf_prefix_update_before ell p a p le_rfl] at h)
        (fun z hz => by
          have h := (pair sign z hz).2.2
          rwa [leaf_child_updated_label ell p hp a] at h)
    have readyH : ∀ᶠ u in atTop, H.Ready next.test.path u := by
      rw [leaf_test_path_of_heq rq tq]
      apply H.eventually_ready
      intro e he
      obtain ⟨t, ht, het⟩ := hH e he
      rw [het]
      exact S₂.family.comparisons_diverge q t ht
    have scalar := leaf_scalar_isolation_of_heq (next.evaluation ()) (S₂.evaluation q)
      rq tq eq p ell a K c H (isolation q)
    have bound : ∀ᶠ u in atTop, ∀ sign z,
        z ∈ (next.test.geometry.room sign p).collar → z.re = u →
        ‖(evaluation sign).jet [] z‖ ≤ K * Real.exp (-c * next.test.path.joinCost p u) := by
      have ready := Hilbert16.PackageProofs.WeightedMaximum.eventually_ready_coupledFarThreshold
        (G := next.coupled) next.control.far ()
      filter_upwards [readyH, eventually_ge_atTop next.test.workingAnchor, ready]
        with u hu ha hn sign z hz heq
      have hw : next.test.InWindow next.coupled.bounds.threshold z.re := by
        rw [heq]
        exact ⟨(sub_le_self _ next.request.backstep_nonnegative).trans ha,
          next.control.far.packet_ready () u hn⟩
      rw [childIsolation_empty_geometric_on sign p ell a (evaluation sign) ⟨hz, hw⟩ hz]
      simpa only [heq] using scalar sign z hz (by simpa only [heq] using ha) (by simpa only [heq] using hu)
    have collar (t : ℝ) (ht : t ∈ earlierChildSet C p ell a) : ∀ᶠ u in atTop,
        ∀ sign (z : ℂ), z.re = u → z ∈ (next.test.geometry.room sign p).collar →
          z ∈ ((Z ⟨t, covers t ht⟩ q).selected.geometry.room sign p).fringe ∧
          ((Z ⟨t, covers t ht⟩ q).selected.geometry.room sign p).good z.re +
            ((Z ⟨t, covers t ht⟩ q).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z := by
      let t' : {t : ℝ // t ∈ paid} := ⟨t, covers t ht⟩
      have ready : ∀ᶠ u in atTop, (Hplace t').Ready (S₂.family.test q).path u := by
        apply (Hplace t').eventually_ready
        intro e he
        obtain ⟨s, hs, hes⟩ := hHplace t' e he
        rw [hes]
        exact S₂.family.comparisons_diverge q s hs
      filter_upwards [ready] with u hu sign z heq hz
      rw [leaf_test_room_of_heq rq tq] at hz
      exact placement t' q sign z hz (by simpa only [heq] using hu)
    exact leaf_child_isolation_with_next (P.selected q) a _ hp next ext paths anchors lifts joins
      evaluation K c hK hc bound collar
  choose I hI using each
  exact ⟨I, hI⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
