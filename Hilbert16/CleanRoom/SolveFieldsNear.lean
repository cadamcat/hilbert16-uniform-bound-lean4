import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolveSlotNear
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The solved fields of a replay from its slot comparisons

On the room of a chart the solved fields are the slots they read. So the
comparisons of the lifted slots with the selected center slots, on frozen
balls inside both rooms, are comparisons of the solved fields, when the
lifted solve reads the slots that the slot map assigns to the center
ones; and the growth of the center slots is the growth of the center
solved fields.
Source: `04-calculus.tex:675–687`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Agree

variable {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

/-- Growth passes to a family agreeing near every point of the cut balls. -/
theorem GrowIn.of_eventuallyEq {order B : ℕ} {f g : ℕ → Space N → ℝ}
    (h : GrowIn a ρ power slice order B f)
    (agree : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      f i =ᶠ[𝓝 x] g i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    GrowIn a ρ power slice order B g := by
  obtain ⟨c₁, K, hc₁, hK, ev₁⟩ := h
  obtain ⟨c₂, hc₂, ev₂⟩ := agree
  refine ⟨min c₁ c₂, K, lt_min hc₁ hc₂, hK, ?_⟩
  filter_upwards [ev₁, ev₂, nonneg] with i e₁ e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  obtain ⟨sf, d⟩ := e₁ x (mem_region_of_le scale (min_le_left _ _) hx)
  have e := e₂ x (mem_region_of_le scale (min_le_right _ _) hx)
  refine ⟨sf.congr_of_eventuallyEq e.symm, fun j hj => ?_⟩
  rw [← (e.iteratedFDeriv ℝ j).self_of_nhds]
  exact d j hj

/-- A comparison passes to families agreeing near every point of the cut
balls. -/
theorem NearIn.of_agree {order A : ℕ} {f f' g g' : ℕ → Space N → ℝ}
    (h : NearIn a ρ power slice order A f' g')
    (agreeF : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      ContDiffAt ℝ order (f i) x ∧ f i =ᶠ[𝓝 x] f' i)
    (agreeG : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      ContDiffAt ℝ order (g' i) x ∧ g' i =ᶠ[𝓝 x] g i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearIn a ρ power slice order A f g :=
  NearIn.trans (NearIn.of_eventuallyEq agreeF nonneg)
    (NearIn.trans h (NearIn.of_eventuallyEq agreeG nonneg) nonneg) nonneg

end Agree

section Fields

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}

/-- Near a point of the room, a solved field is the slot it reads. -/
theorem solveFields_eventuallyEq {z : Space ((n + q) + k)} (hz : z ∈ (Y 0).core.realDomain)
    (l : Fin q) :
    (fun z => solveFields Y indices ready reg z l) =ᶠ[𝓝 z] (Y (indices l)).value := by
  filter_upwards [(Y 0).core.realDomain_open.mem_nhds hz] with z' hz'
  exact solveFields_eq hz' l

/-- A solved field is smooth at a point of the room. -/
theorem solveFields_contDiffAt (order : ℕ) {z : Space ((n + q) + k)}
    (hz : z ∈ (Y 0).core.realDomain) (l : Fin q) :
    ContDiffAt ℝ order (fun z => solveFields Y indices ready reg z l) z :=
  contDiffAt_pi.1 ((solveFields_contDiffOn order).contDiffAt
    ((Y 0).core.realDomain_open.mem_nhds hz)) l

end Fields

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

/-- The slot comparisons of a replay on frozen balls inside both rooms are
comparisons of the solved fields, and the growth of the selected center
slots is the growth of the selected center solved fields. -/
theorem solveFields_of_slots (σ' : Fin (NU + q) → Fin (NW + q)) (τF : Fin KU → Fin KW)
    (τB : Fin (dU + 1) → Fin (dW + 1)) (hidx : ∀ l, idxW l = τB (idx l))
    {a : ℕ → Space ((NW + q) + KW)} {ρ : ℕ → ℝ} {power o A : ℕ}
    {slice : ℕ → Set (Space ((NW + q) + KW))}
    (roomW : RoomIn a ρ power slice (YW 0).core.realDomain)
    (roomU : RoomIn a ρ power slice (select σ' τF ⁻¹' (YU 0).core.realDomain))
    (slotNear : ∀ l, NearIn a ρ power slice o A (fun _ => (YW (τB l)).value)
      (fun _ => (YU l).value ∘ select σ' τF))
    (slotGrow : ∀ l, GrowIn a ρ power slice o 0 (fun _ => (YU l).value ∘ select σ' τF))
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    (∀ l, NearIn a ρ power slice o A (fun _ z => solveFields YW idxW readyW regW z l)
      (fun _ z => solveFields YU idx readyU regU (select σ' τF z) l)) ∧
    ∀ l, GrowIn a ρ power slice o 0
      (fun _ z => solveFields YU idx readyU regU (select σ' τF z) l) := by
  obtain ⟨cW, hcW, evW⟩ := roomW
  obtain ⟨cU, hcU, evU⟩ := roomU
  -- the center fields agree with the center slots near the selected points
  have agreeU : ∀ l, ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice cU i,
      ContDiffAt ℝ o ((YU (idx l)).value ∘ select σ' τF) x ∧
      (YU (idx l)).value ∘ select σ' τF =ᶠ[𝓝 x]
        fun z => solveFields YU idx readyU regU (select σ' τF z) l := by
    intro l
    filter_upwards [evU] with i hi x hx
    have hz : select σ' τF x ∈ (YU 0).core.realDomain := hi hx
    have e := solveFields_eventuallyEq (indices := idx) (ready := readyU) (reg := regU) hz l
    have e' : (fun z => solveFields YU idx readyU regU (select σ' τF z) l) =ᶠ[𝓝 x]
        (YU (idx l)).value ∘ select σ' τF :=
      e.comp_tendsto ((select σ' τF).continuous.tendsto x)
    refine ⟨?_, e'.symm⟩
    have c := (solveFields_contDiffAt (indices := idx) (ready := readyU) (reg := regU) o hz l).comp
      x (select σ' τF).contDiff.contDiffAt
    exact c.congr_of_eventuallyEq e'.symm
  -- the lifted fields agree with the lifted slots near the points of the room
  have agreeW : ∀ l, ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice cW i,
      ContDiffAt ℝ o (fun z => solveFields YW idxW readyW regW z l) x ∧
      (fun z => solveFields YW idxW readyW regW z l) =ᶠ[𝓝 x] (YW (τB (idx l))).value := by
    intro l
    filter_upwards [evW] with i hi x hx
    have hz : x ∈ (YW 0).core.realDomain := hi hx
    refine ⟨solveFields_contDiffAt o hz l, ?_⟩
    have e := solveFields_eventuallyEq (indices := idxW) (ready := readyW) (reg := regW) hz l
    rw [hidx l] at e
    exact e
  exact ⟨fun l => NearIn.of_agree (slotNear (idx l)) ⟨cW, hcW, agreeW l⟩ ⟨cU, hcU, agreeU l⟩
    nonneg, fun l => GrowIn.of_eventuallyEq (slotGrow (idx l))
      ⟨cU, hcU, (agreeU l).mono fun i hi x hx => (hi x hx).2⟩ nonneg⟩

#print axioms GrowIn.of_eventuallyEq
#print axioms NearIn.of_agree
#print axioms solveFields_eventuallyEq
#print axioms solveFields_contDiffAt
#print axioms solveFields_of_slots

end Hilbert16.CleanRoom
