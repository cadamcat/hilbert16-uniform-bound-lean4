import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Certified rebasing with retained angular domains

The same chosen successor keeps every rebase output and lies in the
corresponding original angular room.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

/-- The certified rebase clause with its same-index domain inclusions.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def CertifiedRebaseDomainsClause
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    (V : PacketAvailability C plan) (rateConstant : ℝ)
    (growthBound : PacketRequest m n k b → ℝ)
    (Certified : ∀ R, SelectedHistoryFamily V rateConstant R → Prop) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : SelectedHistoryFamily V rateConstant R),
    Certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → HeldDemandsKept R R' →
    (∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger) →
    OrdinaryRoomFits C (R.withRoom R'.ordinary) R' →
    BackgroundRoomFits C (R.withRoom R'.ordinary) R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits C (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V rateConstant R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ Certified R'' S' ∧ S'.GrowthAt R' growthBound ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain)

/-- Forget the retained domains without changing any chosen successor.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem CertifiedRebaseDomainsClause.forget
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {V : PacketAvailability C plan} {rateConstant : ℝ}
    {growthBound : PacketRequest m n k b → ℝ}
    {Certified : ∀ R, SelectedHistoryFamily V rateConstant R → Prop}
    (h : CertifiedRebaseDomainsClause V rateConstant growthBound Certified) :
    CertifiedRebaseClause V rateConstant growthBound Certified := by
  intro R S hS R' hext held hvalues hfit background
  obtain ⟨R'', href, hext', hfit', hjoins, hcollar, d, hd, hback, next⟩ :=
    h R S hS R' hext held hvalues hfit background
  refine ⟨R'', href, hext', hfit', hjoins, hcollar, d, hd, hback, ?_⟩
  intro shift hshift
  obtain ⟨S', hexact, hfloor, hsucc, hexpr, hclock, hphase, hcert, hgrowth, _⟩ :=
    next shift hshift
  exact ⟨S', hexact, hfloor, hsucc, hexpr, hclock, hphase, hcert, hgrowth⟩

end Hilbert16.OrdinaryPacketPackages
