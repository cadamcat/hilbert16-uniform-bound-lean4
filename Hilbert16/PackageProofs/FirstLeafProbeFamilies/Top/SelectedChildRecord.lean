import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRecordAssembly
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedScalarEvaluation
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SelectedTestFields
/-!
# Isolation records on the same controlled successor

Scalar isolation and earlier-collar placement on a common family give the
full finite transition on each of its actual selected histories.
Source: 03-separation.tex:1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The scalar estimate and placement produce the full record with its next
prefix equal to the already selected quantitative successor. -/
theorem probe_selected_child_records {R R' : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} (hp : p.val + 1 < m) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    {G' : CoupledFamily S'.family S'.evaluation ⟨p.val + 1, hp⟩ (Function.update ell p a)}
    (P' : SelectedCoupledFamily D.pathSupply G')
    (earlier : ∀ q, EarlierChildrenUpgraded (P.selected q) a)
    (shift : ℝ) (hshift : 0 ≤ shift) (successor : S.Successor shift S')
    (extension : LaterRequestExtension R R')
    (prefixLabel : ∀ sign, (sign, ⟨p.castSucc, prefixCoefficients ell p⟩) ∈ R'.labels)
    (child : ∀ sign, (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈ R'.labels)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1)
    (scalar : ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
      (S'.family.test q).workingAnchor ≤ z.re → H.Ready (S'.family.test q).path z.re →
      ‖Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign p).scale p z) *
          ((S'.evaluation q).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
        ((S'.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤
        K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re))
    (collars : ∀ q t (ht : t ∈ earlierChildSet C p ell a), ∀ᶠ u in atTop, ∀ sign (z : ℂ),
      z.re = u → z ∈ ((S'.family.test q).geometry.room sign p).collar →
      z ∈ ((earlier q t ht).selected.geometry.room sign p).fringe ∧
        ((earlier q t ht).selected.geometry.room sign p).good z.re +
          ((earlier q t ht).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z) :
    ∀ q, ∃ I : ChildIsolation (P.selected q) a (earlier q) hp,
      I.next = P'.selected q ∧ I.constant = K ∧ I.precision = c := by
  intro q
  have old := probe_selected_test_fields _ _ (P.request q) (P.tests q)
  have new := probe_selected_test_fields _ _ (P'.request q) (P'.tests q)
  have same : SamePacketPath (P.selected q).test (P'.selected q).test :=
    probe_same_path_trans (probe_same_path_of_heq (P.request q) (P.tests q))
      (probe_same_path_trans (successor q).1
        (probe_same_path_symm (probe_same_path_of_heq (P'.request q) (P'.tests q))))
  have lifts : ((P'.selected q).evaluation ()).lift = ((P.selected q).evaluation ()).lift :=
    (P'.lifts q).trans ((successor q).2.2.1.trans (P.lifts q).symm)
  obtain ⟨start, evaluation, hevaluation⟩ := probe_selected_scalar_evaluation
    (S'.family.test q) (P'.selected q).test (S'.evaluation q) ((P'.selected q).evaluation ())
    (P'.request q) (P'.tests q) (P'.lifts q) p hp ell a prefixLabel child
  have ready : ∀ᶠ u in atTop, H.Ready (S'.family.test q).path u :=
    H.eventually_ready (by
      intro e he
      obtain ⟨t, ht, het⟩ := hH e he
      rw [het]
      exact S'.family.comparisons_diverge q t ht)
  refine probe_child_isolation_on_prefix (P.selected q) a (earlier q) hp (P'.selected q)
    (by simpa only [P.request q, P'.request q] using extension) same
    (by rw [old.2.1, new.2.1, (successor q).2.1]; linarith) lifts ?_ start evaluation K c hK hc ?_ ?_
  · intro sign j hj
    have retained : j ∈ R.retainedJoins := by
      rw [← P.request q]
      exact (P.selected q).control.retained_joins j hj
    have h := (successor q).2.2.2 sign j retained
    rw [new.2.2.2, old.2.2.2]
    refine ⟨h.1, ?_⟩
    intro u hn ho
    rw [new.2.2.1 sign j] at hn
    rw [old.2.2.1 sign j] at ho
    rw [new.2.2.1 sign j, old.2.2.1 sign j]
    exact h.2.1 u hn ho
  · filter_upwards [ready, eventually_ge_atTop (S'.family.test q).workingAnchor,
      eventually_ge_atTop start] with u hu ha hs
    intro sign z hz hzu
    rw [hevaluation sign z hz (hzu.symm ▸ hs), new.1, ← hzu]
    apply scalar q sign z
    · rw [← new.2.2.1 sign p]
      exact hz
    · rwa [hzu]
    · rwa [hzu]
  · intro t ht
    filter_upwards [collars q t ht] with u hu sign z hzu hz
    apply hu sign z hzu
    rwa [← new.2.2.1 sign p]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
