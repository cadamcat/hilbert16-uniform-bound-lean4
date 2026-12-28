import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CoupledPieceGrowth
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.OldJoinQuantitativeBounds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SuccessorOldJoinIdentity
/-!
# Original quantitative bounds on every ready successor collar

One threshold permits the parent join estimate and the upper piece growth
bound at all old successor joins. Both actual background multipliers remain
explicit in the exact identity.
Source: 03-separation.tex:270–294,1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Actual successor collars inherit both quantitative parent estimates at
one allowed threshold chosen before all members, signs, joins and points. -/
theorem probe_successor_old_join_growth
    {R R' : PacketRequest m n k b} {p : Fin m} {ell : Space m} {a : ℝ}
    (hp : p.val + 1 < m)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (shift : ℝ) (successor : S.Successor shift S')
    (kept : ExpressionsKept S.family S'.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (raw : ∀ sign j, j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩) ∈ R'.labels)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
        (((S'.family.test q).geometry.room sign j).domain ∩
          (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign (j j' : Fin m) (hj : j < p) (hj' : j' ≤ p), j'.val = j.val + 1 →
        ∀ z, z ∈ ((S'.family.test q).geometry.room sign j).collar →
          H.Ready (S'.family.test q).path z.re →
          z ∈ ((S.family.test q).geometry.room sign j).collar ∧
          (piece q sign j hj.le).jet [] z - (piece q sign j' hj').jet [] z =
            (((G.packet q sign).piece j hj.le).jet [] z -
              ((G.packet q sign).piece j' hj').jet [] z) *
              Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) +
            ((G.packet q sign).piece j' hj').jet [] z *
              (Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) -
                Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j').scale p z)) ∧
          logPlusNorm (((G.packet q sign).piece j' hj').jet [] z) ≤
            (G.bounds.constant + ∑ l, |ell l|) *
              (((S.family.test q).geometry.determination sign j').scale j' z).re +
            G.bounds.constant * (S.family.test q).path.enteringExceptional j' ∧
          ‖((G.packet q sign).piece j hj.le).jet [] z -
              ((G.packet q sign).piece j' hj').jet [] z‖ ≤
            G.commonBound * Real.exp (-G.sourcePrecision * (S.family.test q).path.joinCost j z.re) := by
  obtain ⟨H₀, hH₀, hjoin⟩ := probe_successor_old_join_identity hp S S' G Q shift
    successor kept clock offset anchor raw piece
  refine ⟨H₀, hH₀, ?_⟩
  intro q sign j j' hj hj' hstep z hz hready₀
  obtain ⟨hw, hparent, hidentity⟩ := hjoin q sign j j' hj hj' hstep z hz hready₀
  refine ⟨hparent, hidentity, ?_, ?_⟩
  · have hidx : (⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ : Fin m) = j' :=
      Fin.ext hstep.symm
    cases hidx
    exact probe_coupled_next_piece_growth G Q q sign j hj hparent hw
  · exact probe_coupled_join_error_uniform G q sign j j' hj hj' hstep hparent hw

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
