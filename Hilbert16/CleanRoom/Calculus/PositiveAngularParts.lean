import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveTargetsAfter
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-! # The angular estimates of a positive scalar from their parts

The angular packet bounds which a request asks of a response, from the presence of the zero-prefix raws, the bounded
and convergent ordinary jets, the decay after a free derivative and the gaps of adjacent zero-prefix raws on the owning
fringe, at one far threshold made of theirs.
Source: `04-calculus.tex:46–77,197–205,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Parts

variable {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- Assemble the angular packet bounds from estimates at the forward targets of the working request.
The lead for the bounds is `max 0 L₁`.
Source: `03-separation.tex:91–101`; `04-calculus.tex:46–77,197–205,540–605`. -/
theorem targetAngularPacketBounds_of_partsUsingOn {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {L₁ : ℝ} (presence : ZeroPrefixPresence O) (jets : ZeroPrefixJetBounds asked O L₁)
    {fixed : Option ℝ}
    (limits : ZeroPrefixJetLimits asked O fixed) (decay : ZeroPrefixFreeDecay asked O fixed) 
    {on : ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn asked O on)
    (past : ∀ i z, max 0 L₁ ≤ familyLead A i z → on i z) :
    TargetAngularPacketBoundsAfter asked (max 0 L₁) O (fixed.map (max 0)) := by
  obtain ⟨f₀, c₀, at₀, own, next⟩ := presence
  obtain ⟨M₁, f₁, M₁pos, c₁, bound⟩ := jets
  obtain ⟨f₂, c₂, converge⟩ := limits
  obtain ⟨f₃, c₃, small⟩ := decay
  obtain ⟨M₄, p, f₄, M₄pos, ppos, c₄, gap⟩ := gaps
  let far : RateThreshold m :=
    ⟨f₀.comparisons ++ (f₁.comparisons ++ (f₂.comparisons ++ (f₃.comparisons ++ f₄.comparisons)))⟩
  have common : CommonFar A far := c₀.append (c₁.append (c₂.append (c₃.append c₄)))
  have conv (L₀ : ℝ) {i : ι} {z : ℂ}
      (h : ForwardTargetFrom A (R.backstep - max 0 L₀) far i z) :
      ForwardTarget A far i z ∧ L₀ ≤ familyLead A i z := by
    refine ⟨⟨?_, h.2.1, h.2.2⟩, ?_⟩
    · linarith [h.1, le_max_left 0 L₀]
    · unfold familyLead
      linarith [h.1, le_max_right 0 L₀]
  let L : ℝ := max 0 L₁
  have hL0 : 0 ≤ L := le_max_left _ _
  have atL : ResponseAtTargetsFrom (R.backstep - L) O far := fun i z target => by
    obtain ⟨starts, ready⟩ := at₀ i z (conv L₁ target).1.left
    exact ⟨fun late => starts (by linarith), ready⟩
  refine ⟨max M₁ M₄, p, far, L, lt_max_of_lt_left M₁pos, ppos, hL0, le_rfl, common, atL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i sign j z hz target => own i sign j z hz (conv L₁ target).1.left
  · exact fun i sign j z hz target => next i sign j z hz (conv L₁ target).1.left
  · exact fun word hw ordinary i sign j z hz target =>
      (bound word hw ordinary i sign j z hz (conv L₁ target).1.right.left (conv L₁ target).2).trans
        (le_max_left _ _)
  · intro word hw ordinary η hη
    obtain ⟨H, L₂, cH, close⟩ := converge word hw ordinary η hη
    exact ⟨H, AngularAccuracyLead.nonnegative fixed L₂, by simp, cH,
      fun i sign j z hz target ready => by
        simp only [AngularAccuracyLead.value_nonnegative] at target
        exact close i sign j z hz (conv (AngularAccuracyLead.value fixed L₂) target).1.right.right.left (conv (AngularAccuracyLead.value fixed L₂) target).2 ready⟩
  · intro word hw l earliest weight η hη
    obtain ⟨H, L₃, cH, tiny⟩ := small word hw l earliest weight η hη
    exact ⟨H, AngularAccuracyLead.nonnegative fixed L₃, by simp, cH,
      fun i sign j hj z hz target ready => by
        simp only [AngularAccuracyLead.value_nonnegative] at target
        exact tiny i sign j hj z hz (conv (AngularAccuracyLead.value fixed L₃) target).1.right.right.right.left (conv (AngularAccuracyLead.value fixed L₃) target).2 ready⟩
  · intro word hw i sign j z hz target
    have atCut : (A.test i).workingAnchor - (R.backstep - max 0 L₁) ≤ z.re := target.1
    have after : max 0 L₁ ≤ familyLead A i z := by
      unfold familyLead
      linarith
    refine (gap word hw i sign j z hz (conv L₁ target).1.right.right.right.right (past i z after)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

theorem targetAngularPacketBounds_of_partsUsing {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {L₁ : ℝ} (presence : ZeroPrefixPresence O) (jets : ZeroPrefixJetBounds asked O L₁)
    {fixed : Option ℝ}
    (limits : ZeroPrefixJetLimits asked O fixed) (decay : ZeroPrefixFreeDecay asked O fixed) (gaps : ZeroPrefixGaps asked O) :
    TargetAngularPacketBoundsAfter asked (max 0 L₁) O (fixed.map (max 0)) :=
  targetAngularPacketBounds_of_partsUsingOn presence jets limits decay (gaps.on (fun _ _ => True)) (fun _ _ _ => trivial)

theorem targetAngularPacketBounds_of_parts {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {L₁ : ℝ} (presence : ZeroPrefixPresence O) (jets : ZeroPrefixJetBounds asked O L₁)
    (limits : ZeroPrefixJetLimits asked O) (decay : ZeroPrefixFreeDecay asked O) (gaps : ZeroPrefixGaps asked O) :
    TargetAngularPacketBoundsAfter asked (max 0 L₁) O :=
  targetAngularPacketBounds_of_partsUsing (fixed := none) presence jets limits decay gaps


end Parts

#print axioms targetAngularPacketBounds_of_parts

end Hilbert16.CleanRoom
