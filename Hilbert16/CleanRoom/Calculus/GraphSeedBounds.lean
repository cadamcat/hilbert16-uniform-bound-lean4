import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphSeedFormula
/-! # Transporting forward bounds to the admitted graph marks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E out : PacketEvaluation C T}

private theorem SeedEvaluationAgreement.raw_jet (h : SeedEvaluationAgreement E out)
    (sign : Bool) (label : PacketLabel m) :
    (out.raw sign label).jet = (E.raw sign label).jet := h.jet (.raw sign label)

private theorem SeedEvaluationAgreement.background_jet (h : SeedEvaluationAgreement E out)
    (sign : Bool) (j l : Fin m) :
    (out.background sign j l).jet = (E.background sign j l).jet := h.jet (.background sign j l)

private theorem SeedEvaluationAgreement.backgroundRaw_jet (h : SeedEvaluationAgreement E out)
    (l : Fin m) (sign : Bool) (label : PacketLabel m) :
    (out.backgroundRaw l sign label).jet = (E.backgroundRaw l sign label).jet :=
  h.jet (.backgroundRaw l sign label)

variable {H : RateThreshold m} {K u : ℝ}

/-- The chosen safe column, including its entering-collar estimates, serves the retagged
evaluation on the same test. Source: `04-calculus.tex:101–122,1077–1087`. -/
theorem safeColumn_on_seed (h : SeedEvaluationAgreement E out) (B : SafeColumn E H K u) :
    SafeColumn out H K u where
  growth := by
    intro sign j α word hw z room column ready demand
    rw [h.raw_jet sign ⟨j.castSucc, α⟩]
    exact B.growth sign j α word hw z room column ready demand
  entering := by
    intro sign j hj α exceptional word hw z collar room ready demand window
    rw [h.raw_jet sign ⟨j.castSucc, α⟩]
    exact B.entering sign j hj α exceptional word hw z collar room ready demand window
  background_growth := by
    intro sign j α l label word hw z room column ready demand
    rw [h.backgroundRaw_jet l sign ⟨j.castSucc, α⟩]
    exact B.background_growth sign j α l label word hw z room column ready demand
  background_entering := by
    intro sign j hj α l label exceptional word hw z collar room ready demand window
    rw [h.backgroundRaw_jet l sign ⟨j.castSucc, α⟩]
    exact B.background_entering sign j hj α l label exceptional word hw z collar room ready demand window

private def sourceOnSeed (h : SeedEvaluationAgreement E out) {sign : Bool} {j : Fin m}
    (S : PacketSource E sign j H) : PacketSource out sign j H where
  support := by
    intro z active
    have supported := S.support active
    cases mech : S.mechanism with
    | cutoff c =>
      have domain : out.cutoffDomain c = E.cutoffDomain c := h.domain (.cutoff c)
      have jet : (out.cutoff c).jet = (E.cutoff c).jet := h.jet (.cutoff c)
      simpa only [mech, SourceMechanism.region, domain, jet] using supported
    | join =>
      simpa only [mech, SourceMechanism.region] using supported
  __ := S

private def decompositionOnSeed (h : SeedEvaluationAgreement E out) {sign : Bool} {j : Fin m}
    {a : PacketAtom C} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)}
    (D : SourceDecomposition E sign j a word direction H) :
    SourceDecomposition out sign j a word direction H where
  source i := sourceOnSeed h (D.source i)
  atom_domain := (h.domain a).symm ▸ D.atom_domain
  exact_sum := by
    intro z hz
    have defect : liftedDefect (a.evaluation out) word direction z =
        liftedDefect (a.evaluation E) word direction z := by
      cases direction <;> simp only [liftedDefect, h.jet a]
    rw [defect]
    exact D.exact_sum z hz
  __ := D

section Family

variable {ι : Type} {A : ControlledPacketTests F b R ι}
  {old new : ∀ i, PacketEvaluation C (A.test i)}

/-- Growth, transitions and the supported source terms carry over on the same working family.
The mechanism, cost and precision of each source term stay fixed.
Source: `04-calculus.tex:95–127,223–241,961–969,1018–1030,1077–1087`. -/
def boundsOnSeed (B : UniformPacketBounds A old)
    (h : ∀ i, SeedEvaluationAgreement (old i) (new i)) : UniformPacketBounds A new where
  coverage := by
    intro i z ready
    have main : (new i).domain = (old i).domain :=
      funext fun sign => funext fun label => (h i).domain (.raw sign label)
    have back : (new i).backgroundRawDomain = (old i).backgroundRawDomain :=
      funext fun l => funext fun sign => funext fun label => (h i).domain (.backgroundRaw l sign label)
    rw [main, back]
    exact B.coverage i z ready
  raw_growth := by
    intro i sign j α word hw z hz
    rw [(h i).raw_jet sign ⟨j.castSucc, α⟩]
    exact B.raw_growth i sign j α word hw z hz
  side_growth := by
    intro i sign j α word hw z hz use
    rw [(h i).raw_jet sign ⟨j.castSucc, α⟩]
    exact B.side_growth i sign j α word hw z hz use
  background_raw_growth := by
    intro i sign j α l demand word hw z hz ready use
    rw [(h i).backgroundRaw_jet l sign ⟨j.castSucc, α⟩]
    exact B.background_raw_growth i sign j α l demand word hw z hz ready use
  background_raw_side := by
    intro i sign j α l demand word hw z hz ready use
    rw [(h i).backgroundRaw_jet l sign ⟨j.castSucc, α⟩]
    exact B.background_raw_side i sign j α l demand word hw z hz ready use
  background_jets := by
    obtain ⟨K, bound⟩ := B.background_jets
    refine ⟨K, fun i sign j l word hw z room ready => ?_⟩
    rw [(h i).background_jet sign j l]
    exact bound i sign j l word hw z room ready
  safe_columns := by
    intro i a start ready
    obtain ⟨u, member, safe⟩ := B.safe_columns i a start ready
    exact ⟨u, member, safeColumn_on_seed (h i) safe⟩
  transition t ht :=
    { B.transition t ht with
      evaluation := fun i => FormulaEvaluation.on_seed ((B.transition t ht).evaluation i) (h i)
      estimate := (B.transition t ht).estimate }
  background_join := by
    intro i sign j next l z room ready
    rw [(h i).background_jet sign j l, (h i).background_jet sign ⟨j.val + 1, next⟩ l]
    exact B.background_join i sign j next l z room ready
  background_fringe := by
    intro i sign j next l z room ready
    rw [(h i).background_jet sign j l, (h i).background_jet sign ⟨j.val + 1, next⟩ l]
    exact B.background_fringe i sign j next l z room ready
  sources i sign j a ha word hw direction :=
    decompositionOnSeed (h i) (B.sources i sign j a ha word hw direction)
  source_count := B.source_count
  source_precision := B.source_precision
  source_prefactor := B.source_prefactor
  source_cost_lower := B.source_cost_lower
  __ := B

end Family

#print axioms safeColumn_on_seed
#print axioms boundsOnSeed

end Hilbert16.CleanRoom
