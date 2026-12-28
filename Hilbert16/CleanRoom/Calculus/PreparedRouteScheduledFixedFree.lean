import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Free corrections along a selected calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m₀ k₀ n₀ m k n d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- At each correction along the specified final samples, the free
part of the correction eventually vanishes. The clocks of the later
operations determine which corrections are read.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269,387–400`. -/
def FixedFreeAlong : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d+1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    ScheduledPreparedChain source free Y B → (ℕ → ℕ) → Prop
  | _, _, _, _, _, _, .start _ _ _, _ => True
  | _, _, _, _, _, _, .startRetested _ _, _ => True
  | _, _, _, _, _, _, .absorb H _ _ read _, v => H.FixedFreeAlong (read.storedMap.subsequence ∘ v)
  | _, _, _, _, _, _, .move H _ step, v => H.FixedFreeAlong (step.clock ∘ v)
  | _, _, _, _, _, _, .narrow H _ _ _ _, v => H.FixedFreeAlong v
  | _, _, _, _, _, _, .implicit H _ _ _ step, v => H.FixedFreeAlong (step.clock ∘ v)
  | _, _, _, _, _, _, .adjust H offset _ _ _, v =>
    H.FixedFreeAlong v ∧ ∀ᶠ a in atTop, packetFreeInput (offset (v a)) = 0
  | _, _, _, _, _, _, .subsequence H t _, v => H.FixedFreeAlong (t ∘ v)

/-- The suffix clocks defining the free corrections compose with
a further selection of the final samples. -/
theorem fixedFreeAlong_comp (H : ScheduledPreparedChain source free Y B)
    {v t : ℕ → ℕ} (fixed : H.FixedFreeAlong v) (strict : StrictMono t) :
    H.FixedFreeAlong (v ∘ t) := by
  induction H generalizing v with
  | start | startRetested => exact True.intro
  | absorb _ _ _ read _ ih => exact ih (v := read.storedMap.subsequence ∘ v) fixed
  | move _ _ step ih => exact ih (v := step.clock ∘ v) fixed
  | narrow _ _ _ _ _ ih => exact ih (v := v) fixed
  | implicit _ _ _ _ step ih => exact ih (v := step.clock ∘ v) fixed
  | adjust _ offset _ _ _ ih =>
    rw [FixedFreeAlong] at fixed ⊢
    exact ⟨ih fixed.1, strict.tendsto_atTop.eventually fixed.2⟩
  | subsequence _ s _ ih => exact ih (v := s ∘ v) fixed

#print axioms fixedFreeAlong_comp

end Hilbert16.CleanRoom.ScheduledPreparedChain
