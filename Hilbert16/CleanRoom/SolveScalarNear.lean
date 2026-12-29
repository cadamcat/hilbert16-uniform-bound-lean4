import Hilbert16.CleanRoom.SolveSlotNear
/-! # The slots of the solved stages of a replay

A slot of a solved stage is, near every point of its room, the slot before
read along the graph of the root. So the comparison of a lifted slot along
the lifted graph with the selected center slot along the center graph is
the comparison of the solved lifted slot with the selected solved center
slot, on the frozen balls about the erased anchors inside both solved
rooms; and the growth of a selected center slot pulls back along the
center graph to the growth of the selected solved center slot.
Source: `04-calculus.tex:943–953`, `05-elimination.tex:319–332,528–556`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology Nat ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Pull

variable {N M : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}
  {a' : ℕ → Space M} {power' : ℕ} {slice' : ℕ → Set (Space M)}

namespace GrowIn

/-- `comp_right` with the growth of the map for its derivatives of positive
order only: the values of the map need not be bounded. -/
theorem comp_right' {order B₀ B : ℕ} {f : ℕ → Space M → ℝ} {Φ : ℕ → Space N → Space M}
    (h : GrowIn a' ρ power' slice' order B₀ f)
    (grow : ∀ l, GrowDIn a ρ power slice order B (fun i x => Φ i x l))
    (maps : MapsRegions a ρ power slice a' power' slice' Φ)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order (B₀ + order * B) (fun i x => f i (Φ i x)) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  obtain ⟨c', K, hc', hK, ev⟩ := h
  obtain ⟨c₁, hc₁, evm⟩ := maps c' hc'
  obtain ⟨c₂, G, hc₂, hG, ev₂⟩ := GrowDIn.uniform grow nonneg
  refine ⟨min c₁ c₂, (order)! * K * (1 + G) ^ order, lt_min hc₁ hc₂, by positivity, ?_⟩
  filter_upwards [ev, evm, ev₂, unit] with i e em e₂ hu x hx
  have hρ := hu.1
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ.le power
  have x₁ := mem_region_of_le scale (min_le_left _ _) hx
  have x₂ := mem_region_of_le scale (min_le_right _ _) hx
  obtain ⟨sf, d⟩ := e _ (em x x₁)
  have sΦ : ContDiffAt ℝ order (Φ i) x := contDiffAt_pi.2 fun l => (e₂ x x₂ l).1
  refine ⟨sf.comp x sΦ, fun j hj => ?_⟩
  have hρ0 : 0 < ρ i ^ B₀ := pow_pos hρ B₀
  have fdb := norm_iteratedFDeriv_comp_le_at (sf.of_le (by exact_mod_cast hj))
    (sΦ.of_le (by exact_mod_cast hj))
    (C := K / ρ i ^ B₀) (D := (1 + G) / ρ i ^ B)
    (fun k hk => by rw [le_div_iff₀ hρ0]; exact d k (hk.trans hj))
    (fun k hk1 hk => growth_powers' hρ hu.2 hG sΦ
      (fun l j' hj1 hj' => (e₂ x x₂ l).2 j' hj1 hj') k hk1 (hk.trans hj))
  have sc := faa_scale hρ hu.2 hG.le (B := B) hj
  have eq : (fun z => f i (Φ i z)) = f i ∘ Φ i := rfl
  rw [eq, pow_add]
  calc ‖iteratedFDeriv ℝ j (f i ∘ Φ i) x‖ * (ρ i ^ B₀ * ρ i ^ (order * B))
      ≤ j ! * (K / ρ i ^ B₀) * ((1 + G) / ρ i ^ B) ^ j * (ρ i ^ B₀ * ρ i ^ (order * B)) :=
        mul_le_mul_of_nonneg_right fdb (by positivity)
    _ = j ! * K * (((1 + G) / ρ i ^ B) ^ j * ρ i ^ (order * B)) * (ρ i ^ B₀ / ρ i ^ B₀) := by
        ring
    _ = j ! * K * (((1 + G) / ρ i ^ B) ^ j * ρ i ^ (order * B)) := by
        rw [div_self hρ0.ne', mul_one]
    _ ≤ j ! * K * (1 + G) ^ order := mul_le_mul_of_nonneg_left sc (by positivity)
    _ ≤ (order)! * K * (1 + G) ^ order :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.factorial_le hj) hK.le) (by positivity)

end GrowIn

end Pull

section Scalar

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}

end Scalar

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

end Hilbert16.CleanRoom
