import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.RegionUniform
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoreTransport
/-! # A stored formula and its lift on the selected coordinates

A formula of the center chart is replayed on the lifted chart by
re-indexing its slots by the slot correspondence and its ordinary and
free inputs by the common coordinates. Read through the selection of
the common coordinates, the center value is the original formula with
leaves read through that selection. So the comparison of the two stored
values is the comparison of one formula on two families of leaves, with
costs fixed by the formula. Source: `05-elimination.tex:241–245,254–262,
264–293,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace PacketFormula

variable {count count' n n' m k k' : ℕ}

/-- Re-indexing the slots after the inputs is re-indexing both at once. -/
theorem map_slots_after (τ : Fin count → Fin count') (σ : Fin n → Fin n') (τF : Fin k → Fin k') :
    ∀ f : PacketFormula count n m k,
      (f.map id σ τF id).map τ id id id = f.map τ σ τF id
  | .base _ => rfl
  | .ordinary _ => rfl
  | .const _ => rfl
  | .monomial _ => rfl
  | .add f g => congrArg₂ PacketFormula.add (map_slots_after τ σ τF f) (map_slots_after τ σ τF g)
  | .mul f g => congrArg₂ PacketFormula.mul (map_slots_after τ σ τF f) (map_slots_after τ σ τF g)
  | .deriv j f => congrArg (PacketFormula.deriv (σ j)) (map_slots_after τ σ τF f)
  | .freeDeriv j f => congrArg (PacketFormula.freeDeriv (τF j)) (map_slots_after τ σ τF f)
  | .analytic s G U args =>
      congrArg (PacketFormula.analytic s G U) (funext fun i => map_slots_after τ σ τF (args i))

/-- Re-indexing slots and inputs keeps the monomials. -/
theorem monomials_map (τ : Fin count → Fin count') (σ : Fin n → Fin n') (τF : Fin k → Fin k') :
    ∀ f : PacketFormula count n m k, (f.map τ σ τF id).Monomials = f.Monomials
  | .base _ => rfl
  | .ordinary _ => rfl
  | .const _ => rfl
  | .monomial _ => rfl
  | .add f g => by
      simp only [map, Monomials]
      rw [monomials_map τ σ τF f, monomials_map τ σ τF g]
  | .mul f g => by
      simp only [map, Monomials]
      rw [monomials_map τ σ τF f, monomials_map τ σ τF g]
  | .deriv _ f => by
      simp only [map, Monomials]
      exact monomials_map τ σ τF f
  | .freeDeriv _ f => by
      simp only [map, Monomials]
      exact monomials_map τ σ τF f
  | .analytic _ _ _ args => by
      simp only [map, Monomials]
      exact iUnion_congr fun i => monomials_map τ σ τF (args i)

/-- The comparison of a lifted formula with the center formula read
through the common coordinates. The costs are fixed by the formula, the
selection and the requested order. -/
theorem near_eval_lifted (B : ℕ) {σ : Fin n → Fin n'} {τF : Fin k → Fin k'}
    (hσ : Function.Injective σ) (hτ : Function.Injective τF) (τ : Fin count → Fin count')
    (f : PacketFormula count n m k) (order : ℕ) :
    ∃ order' cost loss : ℕ,
      ∀ (a : ℕ → Space (n' + k')) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space (n' + k')))
        (baseU : ℕ → Fin count → Space (n + k) → ℝ) (scaleU : ℕ → Space (n + k) → Space m)
        (baseW : ℕ → Fin count' → Space (n' + k') → ℝ) (scaleW : ℕ → Space (n' + k') → Space m),
        Tendsto ρ atTop (𝓝 0) → (∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) →
        (∀ (order : ℕ) (j : Fin n'),
          GrowIn a ρ power slice order B (fun _ x => x (Fin.castAdd k' j))) →
        InsideIn a ρ power slice (fun i l => baseU i l ∘ select σ τF)
          (fun i => scaleU i ∘ select σ τF) (f.map id σ τF id) →
        ∀ A, cost ≤ A →
          LeavesIn a ρ power slice (fun i l => baseU i l ∘ select σ τF)
            (fun i => scaleU i ∘ select σ τF) B (fun i l => baseW i (τ l)) scaleW
            order' A f.Monomials →
          NearIn a ρ power slice order (A - cost)
            (fun i => eval (baseW i) (scaleW i) (f.map τ σ τF id))
            (fun i => eval (baseU i) (scaleU i) f ∘ select σ τF) ∧
          GrowIn a ρ power slice order loss
            (fun i => eval (baseU i) (scaleU i) f ∘ select σ τF) := by
  obtain ⟨order', cost, loss, H⟩ := near_eval_uniform B (f.map id σ τF id) order
  refine ⟨order', cost, loss,
    fun a ρ power slice baseU scaleU baseW scaleW lim unit ordinary inside A hA leaves => ?_⟩
  have e1 : (fun i => eval (baseW i) (scaleW i) (f.map τ σ τF id)) =
      fun i => eval (fun l => baseW i (τ l)) (scaleW i) (f.map id σ τF id) := by
    funext i x
    rw [← map_slots_after τ σ τF f]
    exact eval_map_eqOn τ isOpen_univ (fun _ => rfl) (fun _ _ => rfl) _ (mem_univ x)
  have e2 : (fun i => eval (baseU i) (scaleU i) f ∘ select σ τF) =
      fun i => eval (fun l => baseU i l ∘ select σ τF) (scaleU i ∘ select σ τF)
        (f.map id σ τF id) :=
    funext fun i => (eval_select hσ hτ (baseU i) (scaleU i) f).symm
  have leaves' : LeavesIn a ρ power slice (fun i l => baseU i l ∘ select σ τF)
      (fun i => scaleU i ∘ select σ τF) B (fun i l => baseW i (τ l)) scaleW
      order' A (f.map id σ τF id).Monomials := by
    rw [monomials_map]
    exact leaves
  obtain ⟨near, grow⟩ := H a ρ power slice (fun i l => baseU i l ∘ select σ τF)
    (fun i => scaleU i ∘ select σ τF) (fun i l => baseW i (τ l)) scaleW lim unit ordinary
    inside A hA leaves'
  rw [e1, e2]
  exact ⟨near, grow⟩

end PacketFormula

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The projection to common inputs is the selection of its ordinary
and free coordinates. -/
theorem CommonInputs.project_eq_select {U V : Endpoint source} {extra : ℕ}
    (p : CommonInputs U V extra) (x : Space (V.n + V.k)) :
    p.project x = select p.ordinary (Fin.cast p.free.symm) x := by
  funext i
  induction i using Fin.addCases with
  | left j => simp only [CommonInputs.project, Fin.append_left, select_ordinary]
  | right j => simp only [CommonInputs.project, Fin.append_right, select_free]

#print axioms PacketFormula.map_slots_after
#print axioms PacketFormula.monomials_map
#print axioms PacketFormula.near_eval_lifted
#print axioms CommonInputs.project_eq_select

end Hilbert16.CleanRoom
