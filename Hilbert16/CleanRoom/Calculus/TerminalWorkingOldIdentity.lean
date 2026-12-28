import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathReadiness
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SuccessorOldJoinIdentity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.UpdatedPieceValues
import Hilbert16.Separation.SuccessorFamilies
/-! # Old join comparison at the working cut of the successor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Separation

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R R' : PacketRequest m n k b}

/-- If the shift pays the added backstep, every successor collar point
lies past the working cut of each of the two tests.
Source: `03-separation.tex:91–112,142–147,1211–1287`. -/
theorem _root_.Hilbert16.Blueprint.SelectedHistoryFamily.workingCuts_of_successor_atCollar
    (S : ControlledHistoryFamily D R) {S' : ControlledHistoryFamily D R'} {shift : ℝ}
    (successor : S.Successor shift S') (backstep : R'.backstep ≤ R.backstep + shift)
    (q : ℕ) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((S'.family.test q).geometry.room sign j).collar) :
    (S.family.test q).geometry.commonStart < z.re ∧ (S'.family.test q).workingAnchor - R'.backstep ≤ z.re := by
  have started : ((S'.family.test q).geometry.room sign j).start < z.re := hz.1.1
  rw [(S'.family.test q).geometry.common_start, (S'.family.test q).geometry_backstep] at started
  refine ⟨?_, started.le⟩
  rw [(S.family.test q).geometry_backstep]
  linarith [(successor q).2.1]

end Hilbert16.Separation

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Comparing the old join on the successor collar only needs the shift
which pays the extra backstep. The old and new threshold receipts are
read after their respective working cuts.
Source: `03-separation.tex:91–112,142–147,1211–1287`. -/
theorem leaf_successor_old_join_identity_atWorkingCut_explicit
    {R R' : PacketRequest m n k b} {p : Fin m} {ell : Space m} {a : ℝ}
    (hp : p.val + 1 < m)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (shift : ℝ) (successor : S.Successor shift S')
    (kept : ExpressionsKept S.family S'.family)
    (backstep : R'.backstep ≤ R.backstep + shift)
    (raw : ∀ sign j, j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩) ∈ R'.labels)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
        (((S'.family.test q).geometry.room sign j).domain ∩
          (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) :
    ∃ H : RateThreshold m,
      H.comparisons = Q.far.threshold.comparisons ++ S'.bounds.threshold.comparisons ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign (j j' : Fin m) (hj : j < p) (hj' : j' ≤ p), j'.val = j.val + 1 →
        ∀ z, z ∈ ((S'.family.test q).geometry.room sign j).collar →
          H.Ready (S'.family.test q).path z.re →
          (S.family.test q).InWindow G.bounds.threshold z.re ∧
          z ∈ ((S.family.test q).geometry.room sign j).collar ∧
          (piece q sign j hj.le).jet [] z - (piece q sign j' hj').jet [] z =
            (((G.packet q sign).piece j hj.le).jet [] z -
              ((G.packet q sign).piece j' hj').jet [] z) *
              Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) +
            ((G.packet q sign).piece j' hj').jet [] z *
              (Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) -
                Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j').scale p z)) := by
  let H : RateThreshold m := ⟨Q.far.threshold.comparisons ++ S'.bounds.threshold.comparisons⟩
  refine ⟨H, rfl, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨t, ht, heq⟩ := Q.far.expressions e he
      obtain ⟨s, hs, hts⟩ := kept t ht
      exact ⟨s, hs, heq.trans hts⟩
    · exact S'.bounds.threshold_expressions e he
  · intro q sign j j' hj hj' hstep z hz ready
    obtain ⟨hstart, newCut⟩ := S.workingCuts_of_successor_atCollar successor backstep q hz
    have hfar : Q.far.threshold.Ready (S.family.test q).path z.re :=
      (leaf_same_path_ready (successor q).1 Q.far.threshold z.re).mpr
        (fun e he => ready e (List.mem_append_left _ he))
    have hroom := Q.far.room_ready q z.re hstart hfar sign j
    have hcollar : z ∈ ((S.family.test q).geometry.room sign j).collar :=
      ((successor q).2.2.2 sign j (Q.retained_joins j hj)).2.2 z hz hroom
    have hw : (S.family.test q).InWindow G.bounds.threshold z.re :=
      ⟨by rw [← (S.family.test q).geometry_backstep]; exact hstart.le,
        Q.far.packet_ready q z.re hfar⟩
    have hw' : (S'.family.test q).InWindow S'.bounds.threshold z.re :=
      ⟨newCut, fun e he => ready e (List.mem_append_right _ he)⟩
    have old := Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_join_membership G.bounds.toUniformPacketBounds ell q sign j j' hstep
      (Q.raw_labels sign j hj.le) (Q.raw_labels sign j' hj') hcollar hw
    have new := Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_join_membership S'.bounds.toUniformPacketBounds
      (Function.update ell p a) q sign j j' hstep
      (raw sign j hj.le) (raw sign j' hj') hz hw'
    exact ⟨hw, hcollar, leaf_updated_old_join_identity (S.evaluation q) (S'.evaluation q)
      hp hj.le hj' (successor q).1 (successor q).2.2.1
      ((G.packet q sign).piece j hj.le) ((G.packet q sign).piece j' hj')
      (piece q sign j hj.le) (piece q sign j' hj') z old.1 new.1 old.2 new.2⟩

#print axioms Hilbert16.Blueprint.SelectedHistoryFamily.workingCuts_of_successor_atCollar
#print axioms leaf_successor_old_join_identity_atWorkingCut_explicit

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
