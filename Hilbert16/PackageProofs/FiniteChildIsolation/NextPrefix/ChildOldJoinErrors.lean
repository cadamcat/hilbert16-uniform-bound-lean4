import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.LeadingBuffer
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ClockGate
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.ChildFactors
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.Identities2
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins.NormalizedErrors
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
import Hilbert16.PackageProofs.FiniteChildIsolation.RequestExtension
import Hilbert16.PackageProofs.FiniteChildIsolation.StateFacts
/-!
# Transport of every preceding join to the actual child state

The retained collar lies inside the original collar. Its lifted pieces are
exactly the original pieces times the chosen later normalizing factors.
Source: 03-separation.tex:289–294,1104–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
open Set Filter Hilbert16.Blueprint
open OldJoins
open InnerProxies.Construction (collar_inward_next)
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem child_old_join_errors {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a ε : ℝ) (hε : 0 < ε) (hp : p.val + 1 < m) :
    ∃ H₀ : RateThreshold m, familyGate (V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family H₀ ∧
      ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ H : RateThreshold m, ThresholdAbove (V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family H H₀ →
      ∀ (sign : Bool) (piece : ∀ j : Fin m, j ≤ ⟨p.val + 1, hp⟩ → FormulaEvaluation
          ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ())
          (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
          ((((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign j).domain ∩
            ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).evaluation ()).domain sign
              ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩))
        (j : Fin m) (hj : j < p) (z : ℂ),
        z ∈ (((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).geometry.room sign j).collar →
        H.Ready ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).path z.re →
        ‖(piece j (by change j.val ≤ p.val + 1; have := hj; change j.val < p.val at this; omega)).jet [] z -
          (piece ⟨j.val + 1, by omega⟩ (by change j.val + 1 ≤ p.val + 1; have := hj; change j.val < p.val at this; omega)).jet [] z‖ ≤
          K * Real.exp (-c * ((V.state (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp))).family.test ()).path.joinCost j z.re) := by
  let h := V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  let S := V.state h
  let T := S.family.test ()
  obtain ⟨K, c, hK, hc, hbound⟩ := old_normalized_join_eventually G a
  have hinput : ∀ᶠ u in atTop,
      G.test.geometry.commonStart < u ∧
      (G.test.workingAnchor - G.request.backstep ≤ u ∧
        (G.evaluation ()).coverageThreshold.Ready G.test.path u ∧
        T.workingAnchor - S.request.backstep ≤ u ∧
        (S.evaluation ()).coverageThreshold.Ready T.path u) ∧
      ∀ sign (j : Fin m) (hj : j < p) z,
        z ∈ (G.test.geometry.room sign j).collar → z.re = u →
        ‖((G.coupled.packet () sign).piece j hj.le).jet [] z *
            Complex.exp ((a : ℂ) * (G.test.geometry.determination sign j).scale p z) -
          ((G.coupled.packet () sign).piece ⟨j.val + 1, by omega⟩
            (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z *
            Complex.exp ((a : ℂ) * (G.test.geometry.determination sign ⟨j.val + 1, by omega⟩).scale p z)‖ ≤
          K * Real.exp (-c * G.test.path.joinCost j z.re) := by
    filter_upwards [eventually_gt_atTop G.test.geometry.commonStart,
      eventually_ge_atTop (G.test.workingAnchor - G.request.backstep),
      (G.evaluation ()).coverage_ready,
      eventually_ge_atTop (T.workingAnchor - S.request.backstep),
      (S.evaluation ()).coverage_ready, hbound] with u hs hwG hrG hwS hrS hb
    exact ⟨hs, ⟨hwG, hrG, hwS, hrS⟩, hb⟩
  obtain ⟨H₀, hgate, hH₀⟩ := exists_state_clock_gate S hinput
  refine ⟨H₀, hgate, K, c, hK, hc, ?_⟩
  intro H hAbove sign piece j hj z hz hready
  have hChildRoomStart : (T.geometry.room sign j).start < z.re := hz.1.1
  have hs : T.path.start < z.re := T.geometry.path_start.trans_lt (by
    rw [← T.geometry.common_start sign j]
    exact hChildRoomStart)
  obtain ⟨hcommon, ⟨hwG, hrG, hwS, hrS⟩, hb⟩ := hH₀ z.re hs (hAbove () z.re hready)
  have hjm : j.val + 1 < m := by omega
  have hOldStart : (G.test.geometry.room sign j).start < z.re := by
    simpa only [G.test.geometry.common_start] using hcommon
  have hOld : z ∈ (G.test.geometry.room sign j).collar :=
    V.join_collars G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
      sign j (G.control.retained_joins j hj) hjm z hz hOldStart
  have hOldIn := collar_inward_next G.test.geometry hjm hOld
  have hNewIn := collar_inward_next T.geometry hjm hz
  have hOldNext := hOldIn.1
  have hNewNext := hNewIn.1
  let next : Fin m := ⟨j.val + 1, hjm⟩
  have hnextp : next ≤ p := Nat.succ_le_of_lt hj
  have hnextq : next ≤ (⟨p.val + 1, hp⟩ : Fin m) := by change j.val + 1 ≤ p.val + 1; omega
  have hjq : j ≤ (⟨p.val + 1, hp⟩ : Fin m) := by
    change j.val ≤ p.val + 1; have := hj; change j.val < p.val at this; omega
  have hlabS := (childState_facts G a ε hε hp).1
  have hlabOld (i : Fin m) (hi : i ≤ p) :
      (sign, (⟨i.castSucc, prefixCoefficients ell i⟩ : PacketLabel m)) ∈ S.request.labels :=
    (V.requested G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)).1
      (Finset.mem_union_left _ (G.control.raw_labels sign i hi))
  have hOldRaw₁ : z ∈ (G.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
    (G.evaluation ()).requested_band sign j _ (G.control.raw_labels sign j hj.le)
      ⟨⟨hOld.1, hOldIn.2.1.le⟩, hwG, hrG⟩
  have hOldRaw₂ : z ∈ (G.evaluation ()).domain sign ⟨next.castSucc, prefixCoefficients ell next⟩ :=
    (G.evaluation ()).requested_band sign next _ (G.control.raw_labels sign next hnextp)
      ⟨⟨hOldNext, hOldIn.2.2.le⟩, hwG, hrG⟩
  have hNewRaw₁ : z ∈ (S.evaluation ()).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
    (S.evaluation ()).requested_band sign j _ (hlabOld j hj.le) ⟨⟨hz.1, hNewIn.2.1.le⟩, hwS, hrS⟩
  have hNewRaw₂ : z ∈ (S.evaluation ()).domain sign ⟨next.castSucc, prefixCoefficients ell next⟩ :=
    (S.evaluation ()).requested_band sign next _ (hlabOld next hnextp)
      ⟨⟨hNewNext, hNewIn.2.2.le⟩, hwS, hrS⟩
  have hNewP₁ : z ∈ (T.geometry.room sign j).domain ∩ (S.evaluation ()).domain sign
      ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩ :=
    ⟨hz.1, (S.evaluation ()).requested_band sign j _ (hlabS sign j hjq)
      ⟨⟨hz.1, hNewIn.2.1.le⟩, hwS, hrS⟩⟩
  have hNewP₂ : z ∈ (T.geometry.room sign next).domain ∩ (S.evaluation ()).domain sign
      ⟨next.castSucc, prefixCoefficients (Function.update ell p a) next⟩ :=
    ⟨hNewNext, (S.evaluation ()).requested_band sign next _ (hlabS sign next hnextq)
      ⟨⟨hNewNext, hNewIn.2.2.le⟩, hwS, hrS⟩⟩
  have hfactor₁ := child_piece_factor G a ε hε hp sign j hj.le Set.inter_subset_left
    (piece j hjq) ⟨hOld.1, hOldRaw₁⟩ hz.1 hNewRaw₁ hNewP₁
  have hfactor₂ := child_piece_factor G a ε hε hp sign next hnextp Set.inter_subset_left
    (piece next hnextq) ⟨hOldNext, hOldRaw₂⟩ hNewNext hNewRaw₂ hNewP₂
  have h := hb sign j hj z hOld rfl
  rw [hfactor₁, hfactor₂]
  have hpath := V.same_path G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  have hcost := joinCost_eq_of_same_path hpath j z.re
  simpa only [hcost] using h

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
