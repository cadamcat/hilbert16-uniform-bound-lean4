import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.AnalyticOperations.RawSourceInputs
import Hilbert16.AnalyticOperations.RawSourcePreparation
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
# Original analytic raw inputs on requested regions

Finite source occurrences keep the consumer's sign, owner and region.
Original loose input maps are prepared before the test and supply the
same retained raw determination on bands, collars and owning fringes.
Source: `04-calculus.tex:95–127,245–313,623–652`.
-/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The exact region of one original finite domain use. -/
def analyticUseRegion {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (u : PacketDomainUse m) : Set ℂ :=
  match u.region with
  | .band => (T.geometry.room u.sign u.owner).domain
  | .collar => (T.geometry.room u.sign u.owner).collar
  | .fringe => (T.geometry.room u.sign u.owner).fringe

/-- Each actual main-raw factor is requested on precisely the original
consumer region. Existing background uses need no analytic substitution. -/
def analyticRawSourceDomainUses (A : PacketTuple C s)
    (uses : List (PacketDomainUse m)) : List (PacketDomainUse m) :=
  uses.flatMap fun u => match u.backgroundNode with
    | some _ => []
    | none => (analyticRawInputLabels A u.sign u.label).toList.map
        fun β => { u with label := β }

/-- Retain the band-source plan and add all finite original source uses
before the common test is chosen. -/
def analyticDomainSourcePlan (A : PacketTuple C s) (R : PacketRequest m n k b) :
    PacketPlan R := by
  let P := analyticBandSourcePlan A R
  exact
    { working := { P.working with domainUses := P.working.domainUses ++
        analyticRawSourceDomainUses A R.domainUses }
      refines := P.refines.trans
        ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => List.mem_append_left _ h,
          le_rfl, fun _ => le_rfl, fun _ h => h, Subset.rfl, le_rfl, le_rfl,
          le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩ }

/-- Prepare the supplied original loose maps on the same finite request,
including bands and every retained main-raw source region. -/
def analyticDomainSourcePreparation (A : LooseSourceTuple C s)
    (R : PacketRequest m n k b) :
    CommonSourcePreparation A (analyticDomainSourcePlan A.toPacketTuple R).working :=
  commonSourcePreparation A (analyticDomainSourcePlan A.toPacketTuple R).working

private def rawInputsOnRegion (A : PacketTuple C s)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (inputs : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool) (j : Fin m)
    (μ : Space j.val) (D : Set ℂ) (lift : Tag)
    (lifts : ∀ i, (inputs i).lift sign j = lift)
    (base : ∀ i, D ⊆ (inputs i).domain sign ⟨j.castSucc, 0⟩)
    (factor : ∀ (p : RawPrefixTaylorIndex A sign j.castSucc μ) (q : Fin p.1.val.length),
      D ⊆ (inputs (p.2.val q)).domain sign
        ⟨j.castSucc, exponentCoordinates j.val (p.1.val.get q)⟩) :
    AnalyticRawEvaluationInputs A sign ⟨j.castSucc, μ⟩ D T.input lift :=
  { base := fun _ i => liftedEvaluation_restrict ((inputs i).raw sign ⟨j.castSucc, 0⟩)
      (base i)
    base_lift := fun _ i => ((inputs i).raw_lift sign j 0).trans (lifts i)
    factor := fun _ _ p q => liftedEvaluation_restrict
      ((inputs (p.2.val q)).raw sign
        ⟨j.castSucc, exponentCoordinates j.val (p.1.val.get q)⟩) (factor p q)
    factor_lift := fun _ _ p q => ((inputs (p.2.val q)).raw_lift sign j _).trans
      (lifts (p.2.val q)) }

/-- The input records use the original band on the common window of
the finitely many selected evaluations.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–127,245–313. -/
def analyticRawDomainBandInputs (A : LooseSourceTuple C s) (R : PacketRequest m n k b)
    (T : PacketTest F n b (analyticDomainSourcePreparation A R).request)
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (μ : Space j.val)
    (hμ : (sign, (⟨j.castSucc, μ⟩ : PacketLabel m)) ∈ R.labels) :
    AnalyticRawEvaluationInputs A.toPacketTuple sign ⟨j.castSucc, μ⟩
      {z ∈ (T.geometry.room sign j).belowSide | ∀ i,
        (T.weaken (analyticDomainSourcePreparation A R).refines).InWindow
          (sourceTupleEvaluations A (analyticDomainSourcePlan A.toPacketTuple R).working
            (analyticDomainSourcePreparation A R) T E i).coverageThreshold z.re}
      T.input (E.lift sign j) := by
  classical
  let Q := (analyticDomainSourcePlan A.toPacketTuple R).working
  let P := analyticDomainSourcePreparation A R
  let inputs := sourceTupleEvaluations A Q P T E
  have hproper : j.castSucc.val ≠ m := Nat.ne_of_lt j.isLt
  have room : (T.geometry.room sign j).belowSide ⊆
      ((T.weaken P.refines).geometry.room sign j).belowSide := by
    rw [T.weaken_room_of_backstep P.refines rfl]
  let requested (β : PacketLabel m)
      (hβ : β ∈ analyticRawInputLabels A.toPacketTuple sign ⟨j.castSucc, μ⟩) :
      (sign, β) ∈ Q.labels :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(sign, ⟨j.castSucc, μ⟩), hμ, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩)
  refine rawInputsOnRegion A.toPacketTuple inputs sign j μ _ (E.lift sign j)
    (fun i => congrFun (congrFun (sourceTupleEvaluations_lifts A Q P T E i) sign) j)
    (fun i _ hz => (inputs i).requested_band sign j 0 ?_ ⟨room hz.1, hz.2 i⟩)
    (fun p q _ hz => (inputs (p.2.val q)).requested_band sign j _ ?_ ⟨room hz.1, hz.2 _⟩)
  · apply requested
    simp only [analyticRawInputLabels, ite_eq_right hproper]
    exact Finset.mem_insert_self _ _
  · apply requested
    simp only [analyticRawInputLabels, ite_eq_right hproper]
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩)

/-- A proper raw retains its own determination on the requested
band, collar or preceding fringe in the common input window.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–127,245–313. -/
def analyticRawDomainUseInputs (A : LooseSourceTuple C s) (R : PacketRequest m n k b)
    (T : PacketTest F n b (analyticDomainSourcePreparation A R).request)
    (E : PacketEvaluation C T) (u : PacketDomainUse m) (hu : u ∈ R.domainUses)
    (hmain : u.backgroundNode = none) (j : Fin m) (μ : Space j.val)
    (hlabel : u.label = (⟨j.castSucc, μ⟩ : PacketLabel m))
    (hincidence : u.owner.val = j.val ∨ (u.owner.val + 1 = j.val ∧ u.region = .fringe)) :
    AnalyticRawEvaluationInputs A.toPacketTuple u.sign ⟨j.castSucc, μ⟩
      {z ∈ T.ownerRegion u.sign u.owner u.region | ∀ i,
        (T.weaken (analyticDomainSourcePreparation A R).refines).InWindow
          (sourceTupleEvaluations A (analyticDomainSourcePlan A.toPacketTuple R).working
            (analyticDomainSourcePreparation A R) T E i).coverageThreshold z.re}
      T.input (E.lift u.sign j) := by
  classical
  let Q := (analyticDomainSourcePlan A.toPacketTuple R).working
  let P := analyticDomainSourcePreparation A R
  let inputs := sourceTupleEvaluations A Q P T E
  have hproper : j.castSucc.val ≠ m := Nat.ne_of_lt j.isLt
  let requested (β : PacketLabel m)
      (hβ : β ∈ analyticRawInputLabels A.toPacketTuple u.sign ⟨j.castSucc, μ⟩) :
      {u with label := β} ∈ Q.domainUses := by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨u, hu, ?_⟩
    simp only [hmain]
    exact List.mem_map.mpr ⟨β, Finset.mem_toList.mpr (hlabel.symm ▸ hβ), rfl⟩
  have owner (r : PacketRegion) : T.ownerRegion u.sign u.owner r ⊆
      (T.weaken P.refines).ownerRegion u.sign u.owner r := by
    cases r <;> simp only [PacketTest.ownerRegion, T.weaken_room_of_backstep P.refines rfl] <;>
      exact Set.Subset.rfl
  let cover (i : Fin s) (β : Space j.val)
      (hβ : (⟨j.castSucc, β⟩ : PacketLabel m) ∈
        analyticRawInputLabels A.toPacketTuple u.sign ⟨j.castSucc, μ⟩) :
      {z ∈ T.ownerRegion u.sign u.owner u.region | ∀ l,
        (T.weaken P.refines).InWindow (inputs l).coverageThreshold z.re} ⊆ (inputs i).domain u.sign ⟨j.castSucc, β⟩ := by
    have h := (inputs i).requested_domains {u with label := ⟨j.castSucc, β⟩} (requested _ hβ)
    simp only [hmain] at h
    exact fun _ hz => h (hincidence.elim Or.inl (fun hf => Or.inr (Or.inl hf)))
      ⟨owner u.region hz.1, hz.2 i⟩
  refine rawInputsOnRegion A.toPacketTuple inputs u.sign j μ _ (E.lift u.sign j)
    (fun i => congrFun (congrFun (sourceTupleEvaluations_lifts A Q P T E i) u.sign) j)
    (fun i => cover i 0 ?_) (fun p q => cover (p.2.val q) _ ?_)
  · simp only [analyticRawInputLabels, ite_eq_right hproper]
    exact Finset.mem_insert_self _ _
  · simp only [analyticRawInputLabels, ite_eq_right hproper]
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩)

end Hilbert16.AnalyticOperations
