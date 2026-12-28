import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.PromotionOriginalLimit
import Hilbert16.CleanRoom.Tools.PromotionTaylorTerms
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionGeneralCoarse
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.SelectedLeadingFamily
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # The promotion case in the family form outside the visible mode

A negligible center relative to a nonzero transverse value returns a
visible output. On the original physical hits the normalized scalar has a
nonzero Taylor limit with the transverse width as denominator. There are no
exact zeros in this case, and in the coarse mode the leading monomial is
negligible along a selection, so the immediate coarse family applies.
Source: `05-elimination.tex:687–708,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The visible mode of the promotion case with the coarse family as the
lower assertion. Source: `05-elimination.tex:818–869`. -/
def PromoteVisibleFamily (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.visible δ) r → ∀ Z j l s w θ,
    centerCall X i r (.visible δ) Z j l s w θ → FloorNegligible θ (Z.samples j) →
    CoarseFamily Z j θ → transverse (.visible δ) s w θ →
    lowerWith origin (fun Y j θ => CoarseFamily Y j θ) X.n → VisibleOutput X i

/-- In the promotion case the exact mode cannot occur: the normalized scalar
has a nonzero Taylor limit on the original hits. Source: `05-elimination.tex:836–869`. -/
theorem promote_zeros_impossible {origin : RootCertificate P A} {X Z : Endpoint origin.prepared}
    {i : Fin (X.d+1)} {r : ℕ} {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ} {θ : NumericalWidth}
    (high : 1 < r) (act : active X i .zeros r) (call : centerCall X i r .zeros Z j l s w θ)
    (neg : FloorNegligible θ (Z.samples j)) (trans : transverse .zeros s w θ) : False := by
  obtain ⟨v,hv,nz,G,c,hc,lim,factor⟩ := numeric_limit_of_center (origin := origin) call neg trans high
  have vanish : asks X i .zeros := act.1
  obtain ⟨a,nonzero⟩ := (lim.eventually_ne hc).exists
  have hl : X.leadingSize i nz (s (v a)) ≠ 0 := Real.exp_ne_zero _
  have hG : G a ≠ 0 := fun h => nonzero (by rw [h,zero_div])
  exact (mul_ne_zero hl hG) ((factor a).symm.trans (vanish _))

/-- The coarse mode of the promotion case is the immediate exit along the
selected original hits. Source: `05-elimination.tex:687–708,836–869`. -/
theorem promote_coarse_selection {origin : RootCertificate P A}
    {X Z : Endpoint origin.prepared} {i : Fin (X.d+1)} {r : ℕ} {δ : NumericalWidth}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ} {θ : NumericalWidth}
    (high : 1 < r) (act : active X i (.coarse δ) r) (call : centerCall X i r (.coarse δ) Z j l s w θ)
    (neg : FloorNegligible θ (Z.samples j)) (trans : transverse (.coarse δ) s w θ) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t), 0 < t 0 ∧
      ∀ newNZ : ¬ (X.slots i).core.tree.array.IsZero,
        FloorNegligible (alongFloor δ t ht) (X.leadingSize i newNZ ∘ t) := by
  obtain ⟨v,hv,nz,G,c,hc,lim,factor⟩ := numeric_limit_of_center (origin := origin) call neg trans high
  have strict : StrictMono (s ∘ v) := call.1.2.1.comp hv
  let width := alongFloor θ v hv
  have small : asks X i (.coarse δ) := act.1
  have seen : Visible (alongFloor δ (s ∘ v) strict) width.value := by
    obtain ⟨eq,vanish | ⟨δ',hs,kind,vis⟩⟩ := trans
    · cases vanish
    · have same : δ' = δ := by
        rcases kind with h | h
        · cases h
        · exact (Mode.coarse.inj h).symm
      subst δ'
      obtain ⟨N,hN,bound⟩ := vis
      refine ⟨N,hN,?_⟩
      filter_upwards [hv.tendsto_atTop.eventually bound] with a ha
      change δ.value (s (v a)) ^ N ≤ |θ.value (v a)|
      rw [eq,abs_abs]
      exact ha
  have negligible := VisibleCenter.leading_negligible_of_promoted_limit
    width.positive seen hc lim (Eventually.of_forall factor)
      (negligible_reindex (show FloorNegligible δ (X.samples i) from small) (s ∘ v) strict)
  let t := (s ∘ v) ∘ Nat.succ
  have succStrict : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h
  have ht : StrictMono t := strict.comp succStrict
  have positive : 0 < t 0 := (Nat.zero_le ((s ∘ v) 0)).trans_lt (strict Nat.zero_lt_one)
  refine ⟨t,ht,positive,fun newNZ => ?_⟩
  exact negligible_reindex negligible Nat.succ succStrict

theorem promote_coarse_family {origin : RootCertificate P A} (given : available origin)
    {X Z : Endpoint origin.prepared} {i : Fin (X.d+1)} {r : ℕ} {δ : NumericalWidth}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ} {θ : NumericalWidth}
    (high : 1 < r) (act : active X i (.coarse δ) r) (call : centerCall X i r (.coarse δ) Z j l s w θ)
    (neg : FloorNegligible θ (Z.samples j)) (trans : transverse (.coarse δ) s w θ) :
    CoarseFamily X i δ := by
  obtain ⟨t,ht,positive,negligible⟩ := promote_coarse_selection (origin := origin) high act call neg trans
  exact selected_leading_family origin.prepared given.1 X i δ t ht positive negligible

/-- The promotion case in the family form from its visible mode: the exact
mode cannot occur, and the coarse mode is the immediate exit along the
selected original hits. Source: `05-elimination.tex:687–708,836–869`. -/
theorem promote_family_of_visible (origin : RootCertificate P A)
    (visible : PromoteVisibleFamily origin) :
    PromoteWith origin (fun Y j θ => CoarseFamily Y j θ) := by
  intro given X i r mode high act Z j l s w θ call neg fam trans low
  cases mode with
  | zeros => exact (promote_zeros_impossible (origin := origin) high act call neg trans).elim
  | visible δ => exact visible given X i r δ high act Z j l s w θ call neg fam trans low
  | coarse δ => exact promote_coarse_family given high act call neg trans

#print axioms promote_zeros_impossible
#print axioms promote_coarse_selection
#print axioms promote_coarse_family
#print axioms promote_family_of_visible

end Hilbert16.CleanRoom.InductionCases
