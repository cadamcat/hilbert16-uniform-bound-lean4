import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.AnalyticOperations.RawSourceInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.Retest.PrefixSupport
/-!
# Preparing the finite original inputs of analytic raw sources

The source labels of the fixed finite Taylor formulas are requested before
the common test is chosen. Original loose input maps then supply their
actual evaluations on that same test, with its retained determinations.
Source: `04-calculus.tex:95–109,245–313,623–652`.
-/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Only a proper prefix needs original raw evaluations. Its base and
every actual colored factor occur at that same retained depth. -/
def analyticRawInputLabels (A : PacketTuple C s) (sign : Bool) (α : PacketLabel m) :
    Finset (PacketLabel m) := by
  classical
  exact if α.1.val = m then ∅ else
    insert ⟨α.1, 0⟩ (Finset.univ.biUnion fun p : RawPrefixTaylorIndex A sign α.1 α.2 =>
      Finset.univ.image fun q : Fin p.1.val.length =>
        (⟨α.1, exponentCoordinates α.1.val (p.1.val.get q)⟩ : PacketLabel m))

/-- Add the finite original labels of the requested output bands. The
auxiliary input labels do not become new output demands. -/
def analyticBandSourcePlan (A : PacketTuple C s) (R : PacketRequest m n k b) :
    PacketPlan R := by
  classical
  exact
    { working := { R with labels := R.labels ∪ R.labels.biUnion fun a =>
        (analyticRawInputLabels A a.1 a.2).image fun β => (a.1, β) }
      refines := ⟨Finset.subset_union_left, Subset.rfl, Subset.rfl, fun _ h => h,
        le_rfl, fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl,
        le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩ }

/-- The given loose maps are prepared together for the exact finite raw
source labels before any controlled test or input evaluation is supplied. -/
def analyticBandSourcePreparation (A : LooseSourceTuple C s)
    (R : PacketRequest m n k b) :
    CommonSourcePreparation A (analyticBandSourcePlan A.toPacketTuple R).working :=
  commonSourcePreparation A (analyticBandSourcePlan A.toPacketTuple R).working

/-- One original source evaluation supplies the actual finite input
record where all its finitely many requested inputs are ready.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–127,245–313. -/
def analyticRawBandInputs (A : LooseSourceTuple C s) (R : PacketRequest m n k b)
    (T : PacketTest F n b (analyticBandSourcePreparation A R).request)
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (μ : Space j.val)
    (hμ : (sign, (⟨j.castSucc, μ⟩ : PacketLabel m)) ∈ R.labels) :
    AnalyticRawEvaluationInputs A.toPacketTuple sign ⟨j.castSucc, μ⟩
      {z ∈ (T.geometry.room sign j).belowSide | ∀ i,
        (T.weaken (analyticBandSourcePreparation A R).refines).InWindow
          (sourceTupleEvaluations A (analyticBandSourcePlan A.toPacketTuple R).working
            (analyticBandSourcePreparation A R) T E i).coverageThreshold z.re}
      T.input (E.lift sign j) := by
  classical
  let Q := (analyticBandSourcePlan A.toPacketTuple R).working
  let P := analyticBandSourcePreparation A R
  let inputs := sourceTupleEvaluations A Q P T E
  have room : (T.geometry.room sign j).belowSide ⊆
      ((T.weaken P.refines).geometry.room sign j).belowSide := by
    rw [T.weaken_room_of_backstep P.refines rfl]
  have hproper : j.castSucc.val ≠ m := Nat.ne_of_lt j.isLt
  let requested (β : PacketLabel m)
      (hβ : β ∈ analyticRawInputLabels A.toPacketTuple sign ⟨j.castSucc, μ⟩) :
      (sign, β) ∈ Q.labels :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(sign, ⟨j.castSucc, μ⟩), hμ, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩)
  have hbase : (sign, (⟨j.castSucc, 0⟩ : PacketLabel m)) ∈ Q.labels := by
    apply requested
    simp only [analyticRawInputLabels, ite_eq_right hproper]
    exact Finset.mem_insert_self _ _
  have hfactor (p : RawPrefixTaylorIndex A.toPacketTuple sign j.castSucc μ)
      (q : Fin p.1.val.length) :
      (sign, (⟨j.castSucc, exponentCoordinates j.val (p.1.val.get q)⟩ : PacketLabel m))
        ∈ Q.labels := by
    apply requested
    simp only [analyticRawInputLabels, ite_eq_right hproper]
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩)
  refine
    { base := fun _ i => liftedEvaluation_restrict ((inputs i).raw sign ⟨j.castSucc, 0⟩)
        (fun _ hz => (inputs i).requested_band sign j 0 hbase ⟨room hz.1, hz.2 i⟩)
      base_lift := ?_
      factor := fun _ _ p q => liftedEvaluation_restrict
        ((inputs (p.2.val q)).raw sign
          ⟨j.castSucc, exponentCoordinates j.val (p.1.val.get q)⟩)
        (fun _ hz => (inputs (p.2.val q)).requested_band sign j _ (hfactor p q)
          ⟨room hz.1, hz.2 _⟩)
      factor_lift := ?_ }
  · intro _ i
    exact ((inputs i).raw_lift sign j 0).trans
      (congrFun (congrFun (sourceTupleEvaluations_lifts A Q P T E i) sign) j)
  · intro _ _ p q
    exact ((inputs (p.2.val q)).raw_lift sign j _).trans
      (congrFun (congrFun (sourceTupleEvaluations_lifts A Q P T E (p.2.val q)) sign) j)

end Hilbert16.AnalyticOperations
