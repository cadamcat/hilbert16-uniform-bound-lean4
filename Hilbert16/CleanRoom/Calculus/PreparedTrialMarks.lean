import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The marks and real references of a prepared trial

The serving has the logarithms of its reference paths and covers
their real inputs. An evaluation at these marks needs no further
transfer of germs.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,93–109,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {ι : Type}

/-- An explicit reference pays the carrier of its selected serving. -/
theorem WindowFrameServing.carries_of_explicitReference
    (V : ServedChart C) {n₀ : ℕ} {b₀ : Space n₀} {Q : PacketRequest m n₀ k b₀}
    {B : ControlledPacketTests F b₀ Q ι} {near : Set (ComplexSpace n)} {order : ℕ}
    {X : WindowFrameTrials V.chart near order B}
    (S : WindowFrameServing V.chart V.mark V.power W X)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - Q.backstep)) :
    V.carrier.Carries S.actual :=
  V.carrier_carries.mpr ⟨fun i => S.explicitRules i (explicit i) (fun l =>
    FreePath.monotoneOn_freeReferenceLog _ (explicit i).tuned.follows l),
    fun i => (S.side_power i).le, S.references, S.taylor⟩

/-- At the path marks both directions of the germ read have the empty
additional threshold. -/
theorem germ_reads_of_marked_seeds {A : ControlledPacketTests F b R ι}
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (same : ∀ i, (seed i).lift = mark (A.test i).path.freeLog) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → H.Ready (A.test i).path z.re →
        SameGerms C sign j ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
          SameGerms C sign j (mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) ((A.test i).input z) := by
  refine ⟨⟨[]⟩, fun _ mem => (List.not_mem_nil mem).elim, fun i sign j z _ _ => ?_⟩
  rw [← same i]
  have refl : SameGerms C sign j ((seed i).lift sign j) ((seed i).lift sign j) ((A.test i).input z) :=
    ⟨fun _ _ => .refl _ _ _, fun _ _ _ => .refl _ _ _, fun _ => .refl _ _ _, fun _ => .refl _ _ _⟩
  exact ⟨refl, refl⟩

#print axioms WindowFrameServing.carries_of_explicitReference
#print axioms germ_reads_of_marked_seeds

end Hilbert16.CleanRoom
