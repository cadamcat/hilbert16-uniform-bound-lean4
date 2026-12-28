import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
/-! # The common entire free path of two comparison tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W W' : PacketRequest m n k b} {ι ι' : Type}
  {source source' : Set (Space (n + k))}

/-- The two entire free logarithms that agree on the common path domain
agree everywhere. The common domain contains a real column past both
starts. No equality of the dependent backgrounds is used.
Source: `02-flags.tex:289–364`; `04-calculus.tex:223–231,795–812,927–939`. -/
theorem FreePath.freeLog_eq_of_commonDomain (P Q : FreePath F)
    (pRules : FollowsFreeRules P) (qRules : FollowsFreeRules Q)
    (agree : EqOn P.freeLog Q.freeLog (P.domain ∩ Q.domain)) :
    P.freeLog = Q.freeLog := by
  let t := max P.start Q.start + 1
  let z : ℂ := t
  have inside : z ∈ P.domain ∩ Q.domain :=
    ⟨P.ray t ((le_max_left _ _).trans_lt (lt_add_one _)),
      Q.ray t ((le_max_right _ _).trans_lt (lt_add_one _))⟩
  have neighborhood : ∀ᶠ w in 𝓝 z, w ∈ P.domain ∩ Q.domain :=
    (P.domain_open.inter Q.domain_open).mem_nhds inside
  have near : P.freeLog =ᶠ[𝓝 z] Q.freeLog := neighborhood.mono (fun _ hz => agree hz)
  have everywhere := (FreePath.analytic_freeLog_of_followsFreeRules P pRules).eqOn_of_preconnected_of_eventuallyEq
    (FreePath.analytic_freeLog_of_followsFreeRules Q qRules) convex_univ.isPreconnected (mem_univ z) near
  exact funext fun w => everywhere (mem_univ w)

variable {A : ControlledPacketTests F b W ι} {A' : ControlledPacketTests F b W' ι'}
  {far far' : RateThreshold m} {oldFree oldFree' : Set (Space k)}

/-- The comparison preparation retains the entire independent free path
of its reference test. Source: `04-calculus.tex:223–231,795–812,927–939`. -/
theorem GraphEvaluationFamily.freeLog_eq
    (B : GraphEvaluationFamily source oldFree A far) (i : ι) :
    (B.actual.test i).path.freeLog = (A.test i).path.freeLog :=
  FreePath.freeLog_eq_of_commonDomain _ _ (B.actual.free_rules i) (A.free_rules i) (B.free_log_eq i)

/-- The identifying jets of a pair of served tests are exactly those of
the original pair. Later starts do not change these comparisons.
Source: `04-calculus.tex:223–231,927–939`. -/
theorem GraphEvaluationFamily.jetEquivalent_iff
    (B : GraphEvaluationFamily source oldFree A far)
    (B' : GraphEvaluationFamily source' oldFree' A' far')
    (i : ι) (i' : ι') (r : ℕ) (z : ℂ) :
    TestsJetEquivalent r (B.actual.test i) (B'.actual.test i') z ↔
      TestsJetEquivalent r (A.test i) (A'.test i') z := by
  simp only [TestsJetEquivalent, B.freeLog_eq i, B'.freeLog_eq i', B.ordinary_eq i, B'.ordinary_eq i']

#print axioms FreePath.freeLog_eq_of_commonDomain
#print axioms GraphEvaluationFamily.freeLog_eq
#print axioms GraphEvaluationFamily.jetEquivalent_iff

end Hilbert16.CleanRoom
