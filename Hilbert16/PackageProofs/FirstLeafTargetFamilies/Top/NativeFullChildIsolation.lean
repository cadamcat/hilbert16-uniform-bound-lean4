import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FullChildIsolation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeFiniteEarlierCollars
import Hilbert16.Retest.PrefixSupport
/-!
# Native full isolation with every earlier child covered

A finite collection covering the original paired earlier support supplies
all its raw bounds on one later family. The original transition then has
no unpaid earlier contribution. All successor metadata are retained.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Compute full scalar isolation on the selected successor after paying all earlier terms. -/
theorem leaf_full_child_isolation_with_successor {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)} (P : SelectedCoupledFamily D.pathSupply G)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (hzero : [] ∈ R.derivatives)
    (retained : ∀ {R' : PacketRequest m n k b},
      SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R' → Prop)
    (select : ∀ ε (hε : 0 < ε),
      ∃ T : LeafChildContinuation D (exponentCoordinates m ν) p a S offset ε hε, retained T.next)
    (paid : Finset ℝ) (below : ∀ t ∈ paid, t < a)
    (covers : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) a, t ∈ paid)
    (R₁ : {t : ℝ // t ∈ paid} → PacketRequest m n k b)
    (S₁ : ∀ t, SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant (R₁ t))
    (H₁ : ∀ t : {t : ℝ // t ∈ paid}, CoupledFarThreshold G)
    (Z : ∀ (t : {t : ℝ // t ∈ paid}) q, EarlierChildUpgrade (P.selected q) t.val)
    (K c : {t : ℝ // t ∈ paid} → ℝ)
    (data : ∀ t q, (Z t q).constant = K t ∧ (Z t q).precision = c t ∧
      (Z t q).contourHistory = (S₁ t).history q ∧ (Z t q).far.threshold = (H₁ t).threshold)
    (rooms : ∀ t q sign j u, j ≤ p → ((Z t q).selected.geometry.room sign j).start < u →
      (((S₁ t).family.test q).geometry.room sign j).start < u →
      ((Z t q).selected.geometry.room sign j).good u = (((S₁ t).family.test q).geometry.room sign j).good u ∧
      ((Z t q).selected.geometry.room sign j).collarWidth u = (((S₁ t).family.test q).geometry.room sign j).collarWidth u ∧
      ((Z t q).selected.geometry.room sign j).side u = (((S₁ t).family.test q).geometry.room sign j).side u) :
    ∃ (ε : ℝ) (hε : 0 < ε)
      (T : LeafChildContinuation D (exponentCoordinates m ν) p a S offset ε hε)
      (K₂ c₂ : ℝ) (H : RateThreshold m),
      retained T.next ∧
      (∀ t q, 2 * (T.next.family.test q).geometry.epsilon p ≤ (S₁ t).controls.epsilon p) ∧
      0 < K₂ ∧ 0 < c₂ ∧
      (∀ e ∈ H.comparisons, ∃ s ∈ T.next.family.threshold.comparisons, e.1 = s.1) ∧
      ∀ q sign z, z ∈ ((T.next.family.test q).geometry.room sign p).collar →
        (T.next.family.test q).workingAnchor ≤ z.re → H.Ready (T.next.family.test q).path z.re →
        ‖Complex.exp ((a : ℂ) * ((T.next.family.test q).geometry.determination sign p).scale p z) *
            ((T.next.evaluation q).raw sign ⟨p.castSucc, prefixCoefficients (exponentCoordinates m ν) p⟩).jet [] z -
          ((T.next.evaluation q).raw sign (PacketLabel.child p
            (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z‖ ≤
          K₂ * Real.exp (-c₂ * (T.next.family.test q).path.joinCost p z.re) := by
  classical
  obtain ⟨ε, hε, T, Hraw, hretained, _, _, _, gap, hHraw, _, bound⟩ :=
    leaf_finite_earlier_collars_with_successor (exponentCoordinates m ν) p hp a S P
      clock offset anchor retained select paid below R₁ S₁ H₁ Z K c data rooms
  let Kall : ℝ → ℝ := fun t => if ht : t ∈ paid then K ⟨t, ht⟩ else 1
  let call : ℝ → ℝ := fun t => if ht : t ∈ paid then c ⟨t, ht⟩ / 2 else 1
  have hKall : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) a, 0 < Kall t := by
    intro t ht
    have hpaid := covers t ht
    simpa only [Kall, dif_pos hpaid, ← (data ⟨t, hpaid⟩ 0).1] using
      (Z ⟨t, hpaid⟩ 0).constant_positive
  have hcall : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) a, 0 < call t := by
    intro t ht
    have hpaid := covers t ht
    simpa only [call, dif_pos hpaid, ← (data ⟨t, hpaid⟩ 0).2.1] using
      half_pos (Z ⟨t, hpaid⟩ 0).precision_positive
  have ht : ∀ sign, leafChildTransition (exponentCoordinates m ν) sign p a ∈ T.request.transitions :=
    fun sign => T.refines.2.2.2.2.2.2.1 _
      (leafChildRequest_contains C (exponentCoordinates m ν) R p a ε hε sign).2.2
  obtain ⟨K₂, c₂, hK₂, hc₂, H, hH, isolation⟩ :=
    leaf_child_collar_full_isolation T.next.bounds.toUniformPacketBounds ν p hp a ht
      (fun sign => T.refines.1 (leafChildRequest_contains C (exponentCoordinates m ν) R p a ε hε sign).1)
      (fun sign x hx => T.refines.1
        (leafChildRequest_window_labels C (exponentCoordinates m ν) R p a ε hε sign hx))
      (T.refines.2.2.1 hzero) (T.next.controls.epsilon p) (T.next.controls.epsilon_positive p)
      (fun q => by rw [T.next.controls.epsilon_fixed]) Kall call (fun _ => Hraw)
      hKall hcall (fun _ _ => hHraw) (by
        intro t ht' q sign z hz hr hterm
        have hpaid := covers t ht'
        have hchild := ((T.next.bounds.transition
          (leafChildTransition (exponentCoordinates m ν) sign p a) (ht sign)).truncation.exact_terms t).mp
          (Finset.mem_filter.mp hterm).1
        have hbound := (bound ⟨t, hpaid⟩ q sign z hz hr.2 hchild.1).2
        simpa only [Kall, call, dif_pos hpaid] using hbound)
  exact ⟨ε, hε, T, K₂, c₂, H, hretained, gap, hK₂, hc₂, hH, isolation⟩

/-- Covering every original earlier child yields a full scalar isolation
estimate on the same actual certified successor, at any nonterminal level. -/
theorem leaf_native_full_child_isolation {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν)} (P : SelectedCoupledFamily D.pathSupply G)
    (ha : a = (exponentCoordinates m ν) p ∨ a ∈ earlierChildSet C p (exponentCoordinates m ν) ((exponentCoordinates m ν) p))
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (hzero : [] ∈ R.derivatives)
    (paid : Finset ℝ) (below : ∀ t ∈ paid, t < a)
    (covers : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) a, t ∈ paid)
    (R₁ : {t : ℝ // t ∈ paid} → PacketRequest m n k b)
    (S₁ : ∀ t, SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant (R₁ t))
    (H₁ : ∀ t : {t : ℝ // t ∈ paid}, CoupledFarThreshold G)
    (Z : ∀ (t : {t : ℝ // t ∈ paid}) q, EarlierChildUpgrade (P.selected q) t.val)
    (K c : {t : ℝ // t ∈ paid} → ℝ)
    (data : ∀ t q, (Z t q).constant = K t ∧ (Z t q).precision = c t ∧
      (Z t q).contourHistory = (S₁ t).history q ∧ (Z t q).far.threshold = (H₁ t).threshold)
    (rooms : ∀ t q sign j u, j ≤ p → ((Z t q).selected.geometry.room sign j).start < u →
      (((S₁ t).family.test q).geometry.room sign j).start < u →
      ((Z t q).selected.geometry.room sign j).good u = (((S₁ t).family.test q).geometry.room sign j).good u ∧
      ((Z t q).selected.geometry.room sign j).collarWidth u = (((S₁ t).family.test q).geometry.room sign j).collarWidth u ∧
      ((Z t q).selected.geometry.room sign j).side u = (((S₁ t).family.test q).geometry.room sign j).side u) :
    ∃ (ε : ℝ) (hε : 0 < ε) (R₂ : PacketRequest m n k b) (shift : ℝ)
      (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
      (K₂ c₂ : ℝ) (H : RateThreshold m),
      0 ≤ shift ∧ (leafChildRequest C (exponentCoordinates m ν) R p a ε hε).Refines R₂ ∧
      LaterRequestExtension R R₂ ∧ R₂.retainedJoins = insert p R.retainedJoins ∧
      S₂.Exact ∧ S₂.StartFloor ∧ S.Successor shift S₂ ∧ ExpressionsKept S.family S₂.family ∧
      (∃ e ∈ S₂.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S₂.family ∧ D.uniform_forward_anchors.certified R₂ S₂ ∧
      S₂.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R p a ε hε) D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + (offset + shift)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₂ ∧
      (∀ t q, 2 * (S₂.family.test q).geometry.epsilon p ≤ (S₁ t).controls.epsilon p) ∧
      0 < K₂ ∧ 0 < c₂ ∧
      (∀ e ∈ H.comparisons, ∃ s ∈ S₂.family.threshold.comparisons, e.1 = s.1) ∧
      ∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign p).collar →
        (S₂.family.test q).workingAnchor ≤ z.re → H.Ready (S₂.family.test q).path z.re →
        ‖Complex.exp ((a : ℂ) * ((S₂.family.test q).geometry.determination sign p).scale p z) *
            ((S₂.evaluation q).raw sign ⟨p.castSucc, prefixCoefficients (exponentCoordinates m ν) p⟩).jet [] z -
          ((S₂.evaluation q).raw sign (PacketLabel.child p
            (prefixCoefficients (exponentCoordinates m ν) p) a)).jet [] z‖ ≤
          K₂ * Real.exp (-c₂ * (S₂.family.test q).path.joinCost p z.re) := by
  obtain ⟨ε, hε, T, K₂, c₂, H, _, gap, hK, hc, ready, isolation⟩ :=
    leaf_full_child_isolation_with_successor ν p hp a S P clock offset anchor hzero (fun _ => True)
      (fun δ hδ => by
        obtain ⟨T⟩ := leaf_child_continuation_nonempty (exponentCoordinates m ν) p a S
          certified ha joins items offset anchor δ hδ
        exact ⟨T, trivial⟩)
      paid below covers R₁ S₁ H₁ Z K c data rooms
  exact ⟨ε, hε, T.request, T.shift, T.next, K₂, c₂, H, T.shift_nonneg, T.refines, T.extension,
    T.joins, T.exact_history, T.start_floor, T.successor, T.expressions, T.clock, T.phase,
    T.certified, T.growth, T.anchor, T.items, gap, hK, hc, ready, isolation⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
