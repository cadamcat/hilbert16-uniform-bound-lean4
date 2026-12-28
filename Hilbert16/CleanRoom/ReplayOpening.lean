import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaBounded
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayStore
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.Retest.PrefixSupport
/-! # The slot comparisons of the replay at the opening

At the opening, every slot of the first center chart and every listed
nonnegative monomial is compared with a lifted slot, to a fixed order and
accuracy, on the frozen power balls about the lifted anchors, whose
common inputs select a subsequence of the center anchors. These are the
slot comparisons of the replay with half the Taylor depth as budget. The
center values are positive with bounded jets, so read through the common
inputs they grow with no loss.
Source: `05-elimination.tex:233–300,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}

namespace StageHistory

variable {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {cU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU NU cU} {BU : PacketRegimeWitness (YU 0).core}

/-- A well-formed center formula with bounded monomials, read through the
selection, grows with no loss on the frozen balls about later anchors
that select a subsequence of the center anchors and are selected into
the center room. -/
theorem growIn_select_formed (HU : StageHistory source YU BU)
    (closureU : ∀ g : PacketFormula (dU + 1) NU MU KU, Stage.wellFormed YU BU g → HU.Formed g)
    (f : PacketFormula (dU + 1) NU MU KU) (wf : Stage.wellFormed YU BU f)
    (bounded : ∀ γ ∈ f.Monomials, PacketFormula.BoundedNear BU.point cU
      (fun x => Real.exp (-(∑ i, γ i * (YU 0).scale x i))))
    {NW KW : ℕ} {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
    (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    {k₁ : ℕ} (freeU : Fin k₁ → Fin KU) (freeW : Fin k₁ → Fin KW)
    (hfree : ∀ j, τF (freeU j) = freeW j)
    {a : ℕ → Space (NW + KW)} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (anchor : ∀ᶠ i in atTop, select σ τF (a i) = BU.point (s i))
    {ρ : ℕ → ℝ} {power : ℕ} (lim : Tendsto ρ atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn a ρ power (frozenSlice freeW a) (select σ τF ⁻¹' (YU 0).core.realDomain))
    (order : ℕ) :
    GrowIn a ρ power (frozenSlice freeW a) order 0 (fun _ => HU.value f ∘ select σ τF) := by
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  obtain ⟨ok, result, -⟩ := closureU f wf
  have pos := (HU.formula_bounded f wf ok bounded).2
  have roomU := RoomIn.of_select hσ hτ freeU freeW hfree anchor room
  have roomP := RoomIn.of_restriction_along result.1 BU hs roomU unit'
  exact HU.growIn_select_value f ok pos freeU freeW hfree hs anchor lim order roomP unit

end StageHistory

/-- At the opening pair, the comparisons of the center slots and listed
nonnegative monomials with lifted slots, at one order and accuracy above
the budget, are the slot comparisons of the replay. -/
theorem slotsIn_of_opening {J W : Endpoint source} (p : CommonInputs J W 1)
    (closureJ : ∀ g : PacketFormula (J.d + 1) J.n J.m J.k,
      Stage.wellFormed J.slots J.anchors g → J.history.Formed g)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (anchor : ∀ᶠ a in atTop, p.project (W.anchors.point a) = J.anchors.point (s a))
    {ρ : ℕ → ℝ} {power : ℕ} (lim : Tendsto ρ atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    {k₁ : ℕ} (freeJ : Fin k₁ → Fin J.k) (freeW : Fin k₁ → Fin W.k)
    (hfree : ∀ j, Fin.cast p.free.symm (freeJ j) = freeW j)
    (roomW : RoomIn W.anchors.point ρ power (frozenSlice freeW W.anchors.point)
      W.field.core.realDomain)
    (roomWJ : RoomIn W.anchors.point ρ power (frozenSlice freeW W.anchors.point)
      (p.project ⁻¹' J.field.core.realDomain))
    (budget : ℕ) {r : ℕ} (γs : Fin r → Space J.m)
    (nonneg : ∀ t, 0 ≤ exponentOfCoordinates J.m (γs t))
    (slots : ∀ l : Fin (J.d + 1), ∃ j : Fin (W.d + 1),
      NearIn W.anchors.point ρ power (frozenSlice freeW W.anchors.point) (budget + 1) budget
        (fun _ => (W.slots j).value) (fun _ x => (J.slots l).value (p.project x)))
    (monos : ∀ t : Fin r, ∃ j : Fin (W.d + 1),
      NearIn W.anchors.point ρ power (frozenSlice freeW W.anchors.point) (budget + 1) budget
        (fun _ => (W.slots j).value) (fun _ x => monomialValue J.field (γs t) (p.project x))) :
    SlotsIn J.slots J.anchors W.slots W.anchors p.ordinary (Fin.cast p.free.symm) freeW ρ s power
      budget γs := by
  have hproj : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) :=
    funext p.project_eq_select
  rw [hproj] at anchor roomWJ slots monos
  choose τB hB using slots
  choose τM hM using monos
  have hσ : Function.Injective (⇑p.ordinary) := p.ordinary.injective
  have hτ : Function.Injective (Fin.cast p.free.symm) := Fin.cast_injective _
  refine ⟨τB, τM, hs, anchor, roomW, roomWJ, fun o A hle l => ⟨?_, ?_⟩,
    fun o A hle t => ⟨?_, ?_⟩⟩
  · exact (hB l).of_le (by omega) (by omega) unit
  · exact J.history.growIn_select_formed closureJ (.base l) trivial
      (fun γ hγ => ((Set.mem_empty_iff_false γ).mp hγ).elim) hσ hτ freeJ freeW hfree hs anchor
      lim unit roomWJ o
  · exact (hM t).of_le (by omega) (by omega) unit
  · exact J.history.growIn_select_formed closureJ (.monomial (γs t)) trivial
      (fun γ hγ => by
        rw [Set.mem_singleton_iff.mp hγ]
        exact monomial_boundedNear (J.slots 0) J.anchors (γs t) (nonneg t))
      hσ hτ freeJ freeW hfree hs anchor lim unit roomWJ o

#print axioms StageHistory.growIn_select_formed
#print axioms slotsIn_of_opening

end Hilbert16.CleanRoom
