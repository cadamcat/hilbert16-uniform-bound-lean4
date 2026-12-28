import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.FormulaBounded
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSkeleton
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.MonomialSlots
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAdmissible
import Hilbert16.CleanRoom.StoreCompare
/-! # The lifted store of a center store

A center store is lifted to a later chart by re-indexing it through the
common inputs and reading its monomials from slots. The lifted store
reads no monomial, so neither its value nor its admissibility depends on
the scales of the later chart. It is admissible, positive and storable
there, and its value is close to the center value read through the
common inputs, to an accuracy fixed by the tree of operations of the
center store. Source: `05-elimination.tex:264–300,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {count count' n n' m m' k k' : ℕ}

/-- Re-indexing keeps a formula free of monomials. -/
theorem monomials_map_empty (τ : Fin count → Fin count') (σ : Fin n → Fin n') (τF : Fin k → Fin k')
    (ρm : Space m → Space m') (h : PacketFormula count n m k) (hh : h.Monomials = ∅) :
    (h.map τ σ τF ρm).Monomials = ∅ := by
  induction h with
  | base _ => rfl
  | ordinary _ => rfl
  | const _ => rfl
  | monomial γ => exact absurd hh (Set.singleton_ne_empty γ)
  | add f g ihf ihg =>
    have e := Set.union_empty_iff.mp hh
    simp only [map, Monomials, ihf e.1, ihg e.2, Set.union_empty]
  | mul f g ihf ihg =>
    have e := Set.union_empty_iff.mp hh
    simp only [map, Monomials, ihf e.1, ihg e.2, Set.union_empty]
  | deriv _ f ih => simpa only [map, Monomials] using ih hh
  | freeDeriv _ f ih => simpa only [map, Monomials] using ih hh
  | analytic s G U args ih =>
    have e : ∀ i, (args i).Monomials = ∅ := fun i => Set.iUnion_eq_empty.mp hh i
    simp only [map, Monomials, fun i => ih i (e i), Set.iUnion_empty]

variable (base : Fin count → Space (n + k) → ℝ) (scale : Space (n + k) → Space m)
  (scale' : Space (n + k) → Space m') (ρm : Space m → Space m')

/-- A formula without monomials evaluates without its scales. -/
theorem eval_map_scale (h : PacketFormula count n m k) (hh : h.Monomials = ∅) :
    eval base scale' (h.map id id id ρm) = eval base scale h := by
  induction h with
  | base _ => rfl
  | ordinary _ => rfl
  | const _ => rfl
  | monomial γ => exact absurd hh (Set.singleton_ne_empty γ)
  | add f g ihf ihg =>
    have e := Set.union_empty_iff.mp hh
    funext x
    simp only [map, eval, ihf e.1, ihg e.2]
  | mul f g ihf ihg =>
    have e := Set.union_empty_iff.mp hh
    funext x
    simp only [map, eval, ihf e.1, ihg e.2]
  | deriv j f ih =>
    funext x
    simp only [map, eval, id, ih hh]
  | freeDeriv j f ih =>
    funext x
    simp only [map, eval, id, ih hh]
  | analytic s G U args ih =>
    have e : ∀ i, eval base scale' ((args i).map id id id ρm) = eval base scale (args i) :=
      fun i => ih i (Set.iUnion_eq_empty.mp hh i)
    funext x
    simp only [map, eval, e]

/-- A formula without monomials is admissible without its scales. -/
theorem admissible_map_scale (a : ℕ → Space (n + k)) (b : Space n)
    (h : PacketFormula count n m k) (hh : h.Monomials = ∅) :
    Admissible a b base scale' (h.map id id id ρm) ↔ Admissible a b base scale h := by
  induction h with
  | base _ => exact Iff.rfl
  | ordinary _ => exact Iff.rfl
  | const _ => exact Iff.rfl
  | monomial γ => exact absurd hh (Set.singleton_ne_empty γ)
  | add f g ihf ihg =>
    have e := Set.union_empty_iff.mp hh
    exact and_congr (ihf e.1) (ihg e.2)
  | mul f g ihf ihg =>
    have e := Set.union_empty_iff.mp hh
    exact and_congr (ihf e.1) (ihg e.2)
  | deriv j f ih => exact ih hh
  | freeDeriv j f ih => exact ih hh
  | analytic s G U args ih =>
    have e : ∀ i, eval base scale' ((args i).map id id id ρm) = eval base scale (args i) :=
      fun i => eval_map_scale base scale scale' ρm (args i) (Set.iUnion_eq_empty.mp hh i)
    have e' : ∀ i, Admissible a b base scale' ((args i).map id id id ρm) ↔
        Admissible a b base scale (args i) := fun i => ih i (Set.iUnion_eq_empty.mp hh i)
    simp only [map, Admissible, e, e']

end PacketFormula

namespace StageHistory

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}
  {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {cU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU NU cU} {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}

/-- The lifted store of a center store: re-indexed through the common
inputs, with its monomials read from slots. It is admissible, positive
and storable on the later chart, and close to the center store read
through the common inputs. The leaf depth and the loss of accuracy are
fixed by the tree of operations of the center store and the order. -/
theorem lifted_store (S : Skeleton) (order : ℕ) :
    ∃ depth cost loss : ℕ,
    ∀ (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
      (closureU : ∀ g : PacketFormula (dU + 1) NU MU KU, Stage.wellFormed YU BU g → HU.Formed g)
      (closureW : ∀ g : PacketFormula (dW + 1) NW MW KW, Stage.wellFormed YW BW g → HW.Formed g)
      {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
      (hσ : Function.Injective σ) (hτ : Function.Injective τF) (ρm : Space MU → Space MW)
      {k₁ : ℕ} (freeU : Fin k₁ → Fin KU) (freeW : Fin k₁ → Fin KW)
      (hfree : ∀ j, τF (freeU j) = freeW j)
      {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
      (anchor : ∀ᶠ i in atTop, select σ τF (BW.point i) = BU.point (s i))
      {ρ : ℕ → ℝ} {power : ℕ} (one : 1 ≤ power)
      (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
      (room : RoomIn BW.point ρ power (frozenSlice freeW BW.point)
        (select σ τF ⁻¹' (YU 0).core.realDomain))
      {count' : ℕ} (ι : Fin (dU + 1) → Fin count') (slot : Space MU → Fin count')
      (τ : Fin count' → Fin (dW + 1)) (slotU : Fin count' → Space (NU + KU) → ℝ)
      (f : PacketFormula (dU + 1) NU MU KU), f.skeleton = S → Stage.wellFormed YU BU f →
      (∀ l, slotU (ι l) = (YU l).value) →
      (∀ γ ∈ f.Monomials,
        slotU (slot γ) = fun x => Real.exp (-(∑ j, γ j * (YU 0).scale x j))) →
      ∀ A, cost ≤ A →
      (∀ o A', o + A' ≤ depth + A → ∀ l,
        NearIn BW.point ρ power (frozenSlice freeW BW.point) o A' (fun _ => (YW (τ l)).value)
          (fun _ => slotU l ∘ select σ τF) ∧
        GrowIn BW.point ρ power (frozenSlice freeW BW.point) o 0 (fun _ => slotU l ∘ select σ τF)) →
      ∃ (adm : Stage.wellFormed YW BW (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm))
        (ok : (HW.packet (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm)).isSome)
        (_ : ((HW.packet (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm)).get ok).Positive),
        Stage.canStore YW BW (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm) ok ∧
        NearIn BW.point ρ power (frozenSlice freeW BW.point) order (A - cost)
          (fun _ => HW.value (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm))
          (fun _ => HU.value f ∘ select σ τF) ∧
        GrowIn BW.point ρ power (frozenSlice freeW BW.point) order loss
          (fun _ => HU.value f ∘ select σ τF) := by
  obtain ⟨dA, HA⟩ := PacketFormula.admissible_slotted_skeleton 0 S
  obtain ⟨o', cost, loss, HN⟩ := PacketFormula.near_eval_slotted_skeleton 0 S order
  refine ⟨dA + o', cost, loss, ?_⟩
  intro HU HW closureU closureW σ τF hσ hτ ρm k₁ freeU freeW hfree s hs anchor ρ power one lim
    unit room count' ι slot τ slotU f hf wf hb hm A hA leaves
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  let scaleAny : Space (NW + KW) → Space MU := fun _ => 0
  have hg₀ : ((f.slotMonomials ι slot).map τ σ τF id).Monomials = ∅ := by
    rw [PacketFormula.monomials_map, PacketFormula.monomials_slotMonomials]
  have inside : ∀ h : PacketFormula (dU + 1) NU MU KU, Stage.wellFormed YU BU h →
      PacketFormula.InsideIn BW.point ρ power (frozenSlice freeW BW.point)
        (fun _ i => (YU i).value ∘ select σ τF) (fun _ => (YU 0).scale ∘ select σ τF)
        (h.map id σ τF id) := fun h wh =>
    HU.insideIn_select_of_wellFormed closureU hσ hτ freeU freeW hfree hs anchor one lim unit
      room h wh
  have ordinary : ∀ (o : ℕ) (j : Fin NW), GrowIn BW.point ρ power (frozenSlice freeW BW.point)
      o 0 (fun _ x => x (Fin.castAdd KW j)) := by
    intro o j
    have conv := BW.ordinary_converges
    rw [tendsto_pi_nhds] at conv
    exact GrowIn.coordinate (Fin.castAdd KW j) (conv j) unit'
  have bounded : ∀ g' : PacketFormula (dW + 1) NW MU KW,
      PacketFormula.Admissible BW.point cW (fun i => (YW i).value) scaleAny g' →
      g'.Monomials = ∅ →
      PacketFormula.BoundedNear BW.point cW
        (PacketFormula.eval (fun i => (YW i).value) scaleAny g') := by
    intro g' adm' hg'
    have adm'' : Stage.wellFormed YW BW (g'.map id id id ρm) :=
      (PacketFormula.admissible_map_scale (fun i => (YW i).value) scaleAny (YW 0).scale ρm
        BW.point cW g' hg').mpr adm'
    obtain ⟨ok'', -, -⟩ := closureW _ adm''
    have bd : PacketFormula.BoundedNear BW.point cW (PacketFormula.eval (fun i => (YW i).value)
        (YW 0).scale (g'.map id id id ρm)) :=
      (HW.formula_bounded (g'.map id id id ρm) adm'' ok'' (fun γ hγ => by
        rw [PacketFormula.monomials_map_empty id id id ρm g' hg'] at hγ
        exact ((Set.mem_empty_iff_false γ).mp hγ).elim)).1
    rwa [PacketFormula.eval_map_scale (fun i => (YW i).value) scaleAny (YW 0).scale ρm g' hg']
      at bd
  have adm₀ := HA hσ hτ ι slot τ f hf BU.point cU (fun l => (YU l).value) (YU 0).scale slotU
    BW.point cW ρ power (frozenSlice freeW BW.point) (fun i => (YW i).value) scaleAny s hs anchor
    (fun i => frozenSlice_anchor freeW BW.point i) hb hm lim unit ordinary inside bounded
    (fun o A' hle l => leaves o A' (by omega) l) wf
  have adm : Stage.wellFormed YW BW (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm) :=
    (PacketFormula.admissible_map_scale (fun i => (YW i).value) scaleAny (YW 0).scale ρm
      BW.point cW _ hg₀).mpr adm₀
  obtain ⟨ok, -, storable⟩ := closureW _ adm
  have pos := (HW.formula_bounded _ adm ok (fun γ hγ => by
      rw [PacketFormula.monomials_map_empty id id id ρm _ hg₀] at hγ
      exact ((Set.mem_empty_iff_false γ).mp hγ).elim)).2
  obtain ⟨stored, -⟩ := storable pos
  obtain ⟨near, grow⟩ := HN hσ hτ ι slot τ f hf BW.point ρ power (frozenSlice freeW BW.point)
    (fun _ l => (YU l).value) (fun _ => (YU 0).scale) (fun _ => slotU) (fun _ i => (YW i).value)
    (fun _ => scaleAny) (fun _ l => hb l) (fun _ γ hγ => hm γ hγ) lim unit ordinary
    (inside f wf) A hA (leaves o' A (by omega))
  have e : HW.value (((f.slotMonomials ι slot).map τ σ τF id).map id id id ρm) =
      PacketFormula.eval (fun i => (YW i).value) scaleAny ((f.slotMonomials ι slot).map τ σ τF id) :=
    PacketFormula.eval_map_scale (fun i => (YW i).value) scaleAny (YW 0).scale ρm _ hg₀
  refine ⟨adm, ok, pos, stored, ?_, grow⟩
  rw [e]
  exact near

end StageHistory

#print axioms PacketFormula.monomials_map_empty
#print axioms PacketFormula.eval_map_scale
#print axioms PacketFormula.admissible_map_scale
#print axioms StageHistory.lifted_store

end Hilbert16.CleanRoom
