import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Tracking a pair of computed stores

Each store cuts its own room and takes its own tail. The
calculation on the preceding charts identifies the two new
values with the required precision. The other slots keep
their estimates after both shifts of the indices.
Source: `05-elimination.tex:264–281,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace StageHistory

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}
  {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {cU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU NU cU} {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}

theorem slotsTrack_append (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (closureU : ∀ g : PacketFormula (dU + 1) NU MU KU, Stage.wellFormed YU BU g → HU.Formed g)
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
    (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    {k₁ : ℕ} (freeU : Fin k₁ → Fin KU) (freeW : Fin k₁ → Fin KW)
    (hfree : ∀ j, τF (freeU j) = freeW j)
    {ρ : ℕ → ℝ} {power budget budget' : ℕ}
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (s : ℕ → ℕ)
    {r : ℕ} (γs : Fin r → Space MU)
    (f : PacketFormula (dU + 1) NU MU KU)
    (adm : Stage.wellFormed YU BU f) (ok : (HU.packet f).isSome)
    (pos : ((HU.packet f).get ok).Positive) (can : Stage.canStore YU BU f ok)
    (g : PacketFormula (dW + 1) NW MW KW) (admW : Stage.wellFormed YW BW g)
    (okW : (HW.packet g).isSome) (posW : ((HW.packet g).get okW).Positive)
    (canW : Stage.canStore YW BW g okW)
    (le : budget' ≤ budget)
    (inv : SlotsTrack YU BU YW BW σ τF freeW ρ s power budget γs)
    (values : ∀ o A, o + A ≤ budget' →
      NearIn BW.point ρ power (frozenSlice freeW BW.point) o A (fun _ => HW.value g)
        (fun _ => HU.value f ∘ select σ τF) ∧
      GrowIn BW.point ρ power (frozenSlice freeW BW.point) o 0
        (fun _ => HU.value f ∘ select σ τF)) :
    SlotsTrack (Stage.store YU BU f ok can) (Stage.storeAnchors YU BU f ok HU.ready can)
          (Stage.store YW BW g okW canW) (Stage.storeAnchors YW BW g okW HW.ready canW)
          σ τF freeW (ρ ∘ fun a => a + (Stage.store_tail YW BW g okW HW.ready canW).choose)
          (fun a => s (a + (Stage.store_tail YW BW g okW HW.ready canW).choose) -
            (Stage.store_tail YU BU f ok HU.ready can).choose)
          power budget' γs := by
  obtain ⟨τB, τM, track, roomW, roomWU, leavesB, leavesM⟩ := inv
  have anchor : ∀ᶠ i in atTop, select σ τF (BW.point i) = select σ τF (BW.point i) :=
    Eventually.of_forall fun _ => rfl
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have roomU := RoomIn.of_select hσ hτ freeU freeW hfree anchor roomWU
  obtain ⟨ok₂, result, -⟩ := closureU f adm
  have roomP := RoomIn.of_restriction_tracking result.1 BU track roomU unit'
  have dom := Stage.store_domain YU BU f ok can 0
  have roomP' : RoomIn (fun i => select σ τF (BW.point i)) ρ power
      (frozenSlice freeU (fun i => select σ τF (BW.point i)))
      (Stage.store YU BU f ok can 0).core.realDomain := by
    rw [dom]
    exact roomP
  have back := RoomIn.to_select freeU freeW hfree anchor roomP'
  have hW := tendsto_add_atTop_nat (Stage.store_tail YW BW g okW HW.ready canW).choose
  have roomR := back.reindex hW
  have nonneg' := hW.eventually nonneg
  have openU := (Stage.store YU BU f ok can 0).core.realDomain_open
  refine ⟨fun l => Fin.lastCases (motive := fun _ => Fin (dW + 1 + 1)) (Fin.last (dW + 1))
      (fun l => (τB l).castSucc) l,
    fun t => (τM t).castSucc, ?_, HW.roomIn_absorb g admW okW posW canW roomW unit', roomR,
    ?_, ?_⟩
  · exact track.shift (Stage.store_tail YU BU f ok HU.ready can).choose
      (Stage.store_tail YW BW g okW HW.ready canW).choose
  · intro o A hle l
    induction l using Fin.lastCases with
    | last =>
      obtain ⟨near, gr⟩ := values o A hle
      have nearW := HW.store_last_near g admW okW posW canW freeW near roomW unit'
      have eqU : EqOn (HU.value f) (Stage.store YU BU f ok can (Fin.last (dU + 1))).value
          (Stage.store YU BU f ok can 0).core.realDomain := fun y hy =>
        (HU.store_last_value f adm ok pos can y hy).symm
      simp only [Fin.lastCases_last]
      exact ⟨NearIn.select_congr (u := HU.value f) openU eqU nearW roomR nonneg',
        GrowIn.select_congr (u := HU.value f) openU eqU (gr.reindex hW) roomR nonneg'⟩
    | cast l =>
      obtain ⟨nB, gB⟩ := leavesB o A (by omega) l
      simp only [Fin.lastCases_castSucc]
      rw [Stage.store_value_castSucc YU BU f ok can l]
      exact ⟨HW.store_old_near g admW okW posW canW freeW (τB l) nB, gB.reindex hW⟩
  · intro o A hle t
    obtain ⟨nM, gM⟩ := leavesM o A (by omega) t
    have eqM : EqOn (monomialValue (YU 0) (γs t))
        (monomialValue (Stage.store YU BU f ok can 0) (γs t))
        (Stage.store YU BU f ok can 0).core.realDomain := by
      intro y hy
      simp only [monomialValue, Stage.store_scale YU BU f ok can hy]
    exact ⟨NearIn.select_congr openU eqM
        (HW.store_old_near g admW okW posW canW freeW (τM t) nM) roomR nonneg',
      GrowIn.select_congr openU eqM (gM.reindex hW) roomR nonneg'⟩

end StageHistory

#print axioms StageHistory.slotsTrack_append

end Hilbert16.CleanRoom
