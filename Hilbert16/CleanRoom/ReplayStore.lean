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
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSkeleton
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MonomialSlots
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.RegionSelect
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreLift
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoreTransport
/-! # A center store replayed on the lifted chart

A center store is replayed by its lifted store. The slot comparisons of
the replay survive: the old slots and monomials keep their comparisons
about the new anchors, and the new center slot is compared with the new
lifted slot. The accuracy budget before the store is fixed by the tree
of operations of the store and the budget wanted after it.
Source: `05-elimination.tex:254–300,319–332,425–435`. -/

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

/-- A positive center value, read through the selection, grows with no
loss on the frozen balls about later anchors that select a subsequence
of the center anchors. -/
theorem growIn_select_value (HU : StageHistory source YU BU) (f : PacketFormula (dU + 1) NU MU KU)
    (ok : (HU.packet f).isSome) (pos : ((HU.packet f).get ok).Positive)
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW} {k₁ : ℕ} (freeU : Fin k₁ → Fin KU)
    (freeW : Fin k₁ → Fin KW) (hfree : ∀ j, τF (freeU j) = freeW j)
    {a : ℕ → Space (NW + KW)} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (anchor : ∀ᶠ i in atTop, select σ τF (a i) = BU.point (s i))
    {ρ : ℕ → ℝ} {power : ℕ} (lim : Tendsto ρ atTop (𝓝 0)) (order : ℕ)
    (room : RoomIn (BU.point ∘ s) ρ power (frozenSlice freeU (BU.point ∘ s))
      ((HU.packet f).get ok).core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power (frozenSlice freeW a) order 0 (fun _ => HU.value f ∘ select σ τF) := by
  have positive : ∀ᶠ i in atTop, 0 < ρ i := unit.mono fun _ h => h.1
  have g := HU.growIn_value_along f ok pos order hs lim positive
    (frozenSlice freeU (BU.point ∘ s)) room
  have maps := MapsRegions.select_frozen (ρ := ρ) (power := power) freeU freeW hfree anchor
  exact GrowIn.comp_right_d (Φ := fun _ => select σ τF) g
    (fun j => GrowDIn.of_clm ((ContinuousLinearMap.proj j).comp (select σ τF))) maps unit

/-- A center store is replayed by its lifted store, keeping the slot
comparisons. -/
theorem slotsIn_store (S : Skeleton) (budget' : ℕ) : ∃ budget : ℕ,
    ∀ (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
      (closureU : ∀ g : PacketFormula (dU + 1) NU MU KU, Stage.wellFormed YU BU g → HU.Formed g)
      (closureW : ∀ g : PacketFormula (dW + 1) NW MW KW, Stage.wellFormed YW BW g → HW.Formed g)
      {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
      (hσ : Function.Injective σ) (hτ : Function.Injective τF) (ρm : Space MU → Space MW)
      {k₁ : ℕ} (freeU : Fin k₁ → Fin KU) (freeW : Fin k₁ → Fin KW)
      (hfree : ∀ j, τF (freeU j) = freeW j)
      {ρ : ℕ → ℝ} {power : ℕ} (one : 1 ≤ power)
      (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (s : ℕ → ℕ)
      {r : ℕ} (γs : Fin r → Space MU)
      (f : PacketFormula (dU + 1) NU MU KU), f.skeleton = S → f.Monomials ⊆ Set.range γs →
      ∀ (adm : Stage.wellFormed YU BU f) (ok : (HU.packet f).isSome)
        (pos : ((HU.packet f).get ok).Positive) (can : Stage.canStore YU BU f ok),
      SlotsIn YU BU YW BW σ τF freeW ρ s power budget γs →
      ∃ (g : PacketFormula (dW + 1) NW MW KW) (admW : Stage.wellFormed YW BW g)
        (okW : (HW.packet g).isSome) (posW : ((HW.packet g).get okW).Positive)
        (canW : Stage.canStore YW BW g okW),
        SlotsIn (Stage.store YU BU f ok can) (Stage.storeAnchors YU BU f ok HU.ready can)
          (Stage.store YW BW g okW canW) (Stage.storeAnchors YW BW g okW HW.ready canW)
          σ τF freeW (ρ ∘ fun a => a + (Stage.store_tail YW BW g okW HW.ready canW).choose)
          (fun a => s (a + (Stage.store_tail YW BW g okW HW.ready canW).choose) -
            (Stage.store_tail YU BU f ok HU.ready can).choose)
          power budget' γs := by
  choose dep cost loss L using fun o : Fin (budget' + 1) =>
    lifted_store (source := source) (YU := YU) (BU := BU) (YW := YW) (BW := BW) S o
  refine ⟨budget' + ∑ o, (dep o + cost o), ?_⟩
  intro HU HW closureU closureW σ τF hσ hτ ρm k₁ freeU freeW hfree ρ power one lim unit s r γs f
    hS hΓ adm ok pos can inv
  obtain ⟨τB, τM, hs, anchor, roomW, roomWU, leavesB, leavesM⟩ := inv
  have single : ∀ o : Fin (budget' + 1), dep o + cost o ≤ ∑ o', (dep o' + cost o') := fun o =>
    Finset.single_le_sum (f := fun o' => dep o' + cost o') (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ o)
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  classical
  let slot : Space MU → Fin (dU + 1 + r) := fun γ =>
    if h : ∃ t, γs t = γ then Fin.natAdd (dU + 1) (Classical.choose h) else Fin.castAdd r 0
  let slotU : Fin (dU + 1 + r) → Space (NU + KU) → ℝ :=
    Fin.append (fun l => (YU l).value) (fun t => monomialValue (YU 0) (γs t))
  let τ : Fin (dU + 1 + r) → Fin (dW + 1) := Fin.append τB τM
  have hb : ∀ l, slotU (Fin.castAdd r l) = (YU l).value := fun l => Fin.append_left _ _ l
  have hm : ∀ γ ∈ f.Monomials,
      slotU (slot γ) = fun x => Real.exp (-(∑ j, γ j * (YU 0).scale x j)) := by
    intro γ hγ
    have h : ∃ t, γs t = γ := hΓ hγ
    have e : slot γ = Fin.natAdd (dU + 1) (Classical.choose h) := dif_pos h
    rw [e]
    have e2 : slotU (Fin.natAdd (dU + 1) (Classical.choose h)) =
        monomialValue (YU 0) (γs (Classical.choose h)) := Fin.append_right _ _ _
    rw [e2, Classical.choose_spec h]
    rfl
  have leaves : ∀ o A, o + A ≤ budget' + ∑ o', (dep o' + cost o') → ∀ l,
      NearIn BW.point ρ power (frozenSlice freeW BW.point) o A (fun _ => (YW (τ l)).value)
        (fun _ => slotU l ∘ select σ τF) ∧
      GrowIn BW.point ρ power (frozenSlice freeW BW.point) o 0
        (fun _ => slotU l ∘ select σ τF) := by
    intro o A hle l
    induction l using Fin.addCases with
    | left l =>
      have e1 : τ (Fin.castAdd r l) = τB l := Fin.append_left _ _ l
      rw [e1, hb l]
      exact leavesB o A hle l
    | right t =>
      have e1 : τ (Fin.natAdd (dU + 1) t) = τM t := Fin.append_right _ _ t
      have e2 : slotU (Fin.natAdd (dU + 1) t) = monomialValue (YU 0) (γs t) :=
        Fin.append_right _ _ t
      rw [e1, e2]
      exact leavesM o A hle t
  have call := fun (o : Fin (budget' + 1)) (A : ℕ)
      (hA : A + cost o + dep o ≤ budget' + ∑ o', (dep o' + cost o')) =>
    L o HU HW closureU closureW hσ hτ ρm freeU freeW hfree hs anchor one lim unit roomWU
      (Fin.castAdd r) slot τ slotU f hS adm hb hm (A + cost o) (Nat.le_add_left _ _)
      (fun o' A' hle' l => leaves o' A' (by omega) l)
  let g : PacketFormula (dW + 1) NW MW KW :=
    ((f.slotMonomials (Fin.castAdd r) slot).map τ σ τF id).map id id id ρm
  obtain ⟨admW, okW, posW, canW, -, -⟩ :=
    call ⟨0, Nat.succ_pos _⟩ 0 (by have := single ⟨0, Nat.succ_pos _⟩; omega)
  refine ⟨g, admW, okW, posW, canW, ?_⟩
  -- the center room selected from the lifted balls, in the stored domain
  have roomU := RoomIn.of_select hσ hτ freeU freeW hfree anchor roomWU
  obtain ⟨ok₂, result, -⟩ := closureU f adm
  have roomP := RoomIn.of_restriction_along result.1 BU hs roomU unit'
  have dom := Stage.store_domain YU BU f ok can 0
  have roomP' : RoomIn (BU.point ∘ s) ρ power (frozenSlice freeU (BU.point ∘ s))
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
    fun t => (τM t).castSucc, ?_, ?_, HW.roomIn_absorb g admW okW posW canW roomW unit', roomR,
    ?_, ?_⟩
  · exact (tendsto_sub_atTop_nat _).comp (hs.comp hW)
  · have a1 := hW.eventually anchor
    have a2 := (hs.comp hW).eventually
      (eventually_ge_atTop (Stage.store_tail YU BU f ok HU.ready can).choose)
    filter_upwards [a1, a2] with a h1 h2
    exact h1.trans (congrArg BU.point (Nat.sub_add_cancel h2).symm)
  · intro o A hle l
    induction l using Fin.lastCases with
    | last =>
      have ho : o < budget' + 1 := by omega
      obtain ⟨-, -, -, -, near, -⟩ := call ⟨o, ho⟩ A (by have := single ⟨o, ho⟩; omega)
      rw [Nat.add_sub_cancel] at near
      have nearW := HW.store_last_near g admW okW posW canW freeW near roomW unit'
      have eqU : EqOn (HU.value f) (Stage.store YU BU f ok can (Fin.last (dU + 1))).value
          (Stage.store YU BU f ok can 0).core.realDomain := fun y hy =>
        (HU.store_last_value f adm ok pos can y hy).symm
      have gr := HU.growIn_select_value f ok pos freeU freeW hfree hs anchor lim o roomP unit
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

#print axioms StageHistory.growIn_select_value
#print axioms StageHistory.slotsIn_store

end Hilbert16.CleanRoom
