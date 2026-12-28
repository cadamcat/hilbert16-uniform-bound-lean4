import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Input side demands inside the polynomial source demand -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:292–304; 03-separation.tex:142–147.
Each input demand is at most its absolute value and hence the finite sum.
The other two summands in polySideNeed are nonnegative: the existing parent
term by polyGrowthConst_nonneg, and the new fringe term by abs_nonneg.
Apply hside; the source request keeps R.minimumSideWeight definitionally.
-/
/-- The prepared side demand pays each input map's side demand.
Source: 04-calculus.tex:292–304; 03-separation.tex:142–147. -/
theorem polyInput_sideNeed_le (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (K : ℝ)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) (e : Fin s) :
    (A.evaluationMap e).sideNeed
      (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R)) K ≤
      (polyOrdinarySourceRequest A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R)).minimumSideWeight := by
  have hgrowth : 0 ≤ polyGrowthTransport A p R K := by
    unfold polyGrowthTransport
    have hconst : 0 ≤ polyGrowthConst A.toPacketTuple p (polyGrowthLabels R) R.derivatives
        (polyInputGrowth A p R K) 1 :=
      polyGrowthConst_nonneg A.toPacketTuple p (polyGrowthLabels R) R.derivatives
        (polyInputGrowth A p R K) (by norm_num)
    linarith [abs_nonneg K]
  have hbase : 0 ≤ 4 * (polyGrowthTransport A p R K + 1) := by
    positivity
  have hsum_le :
      (∑ j : Fin s, |(A.evaluationMap j).sideNeed
        (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p R)) K|) ≤ R.minimumSideWeight := by
    have hnonneg :
        0 ≤ 4 * (polyGrowthTransport A p R K + 1) + |polyFringeSideNeed A p R K| :=
      add_nonneg hbase (abs_nonneg _)
    have hside' :
        4 * (polyGrowthTransport A p R K + 1) + |polyFringeSideNeed A p R K| +
          ∑ j : Fin s, |(A.evaluationMap j).sideNeed
            (polyOrdinarySourceRequest A.toPacketTuple p
              (polyTransitionClosure A.toPacketTuple p R)) K| ≤ R.minimumSideWeight := by
      simpa [polySideNeed] using hside
    linarith
  change (A.evaluationMap e).sideNeed
      (polyOrdinarySourceRequest A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R)) K ≤ R.minimumSideWeight
  calc
    _ ≤ |(A.evaluationMap e).sideNeed
        (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p R)) K| := le_abs_self _
    _ ≤ ∑ j : Fin s, |(A.evaluationMap j).sideNeed
        (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p R)) K| :=
      Finset.single_le_sum (f := fun j : Fin s => |(A.evaluationMap j).sideNeed
        (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p R)) K|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
    _ ≤ R.minimumSideWeight := hsum_le

end Hilbert16.PacketCalculus
