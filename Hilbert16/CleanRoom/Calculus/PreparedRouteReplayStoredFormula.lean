import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteStoredSlots
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Store
/-! # Literal formulas retained by an ordinary replay store -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d+1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {ready : PreparedRawReady LaterWords Y} {v : Space (n+k) → ℝ}
  (read : (PreparedState.initial (A := B) ready).Reading v)

/-- Reindexing the stored base slots preserves the literal formula,
including each actual derivative, throughout the new real domain.
Source: `04-calculus.tex:197–241,623–652`; `05-elimination.tex:264–281,307–332`. -/
theorem stored_formula_value (f : PacketFormula (d+1) n m k) :
    EqOn (PacketFormula.value read.stored (f.map Fin.castSucc id id id)) (PacketFormula.value Y f) (read.stored 0).core.realDomain := by
  induction f with
  | base i => exact read.stored_old_value i
  | ordinary _ => exact fun _ _ => rfl
  | const _ => exact fun _ _ => rfl
  | monomial γ =>
    intro x hx
    have same : (read.stored 0).scale x = (Y 0).scale x :=
      funext fun j => read.storedMap.current_scale x hx j
    simp only [PacketFormula.map, id_eq, PacketFormula.value, eval, same]
  | add _ _ h₁ h₂ =>
    exact fun _ hx => congrArg₂ (· + ·) (h₁ hx) (h₂ hx)
  | mul _ _ h₁ h₂ =>
    exact fun _ hx => congrArg₂ (· * ·) (h₁ hx) (h₂ hx)
  | deriv i f ih =>
    intro x hx
    have within : ∀ᶠ y in 𝓝 x, y ∈ (read.stored 0).core.realDomain :=
      (read.stored 0).core.realDomain_open.mem_nhds hx
    have localEq : PacketFormula.value read.stored (f.map Fin.castSucc id id id) =ᶠ[𝓝 x]
        PacketFormula.value Y f := within.mono fun _ hz => ih hz
    change fderiv ℝ (PacketFormula.value read.stored (f.map Fin.castSucc id id id)) x (Pi.single (Fin.castAdd k i) 1) =
      fderiv ℝ (PacketFormula.value Y f) x (Pi.single (Fin.castAdd k i) 1)
    rw [localEq.fderiv_eq]
  | freeDeriv i f ih =>
    intro x hx
    have within : ∀ᶠ y in 𝓝 x, y ∈ (read.stored 0).core.realDomain :=
      (read.stored 0).core.realDomain_open.mem_nhds hx
    have localEq : PacketFormula.value read.stored (f.map Fin.castSucc id id id) =ᶠ[𝓝 x]
        PacketFormula.value Y f := within.mono fun _ hz => ih hz
    change fderiv ℝ (PacketFormula.value read.stored (f.map Fin.castSucc id id id)) x (Pi.single (Fin.natAdd n i) 1) =
      fderiv ℝ (PacketFormula.value Y f) x (Pi.single (Fin.natAdd n i) 1)
    rw [localEq.fderiv_eq]
  | analytic s G U fs ih =>
    intro x hx
    exact congrArg (fun z : ComplexSpace s => (G z).re) (funext fun i => congrArg Complex.ofReal (ih i hx))

/-- The selected next formula remains admissible after storing an earlier
one. Its analytic arguments retain their actual limits on the selected
tail and their bounds on a smaller ordinary room.
Source: `04-calculus.tex:197–241,561–605,623–652`; `05-elimination.tex:439–489`. -/
theorem stored_formula_wellFormed (f : PacketFormula (d+1) n m k) (valid : Stage.wellFormed Y B f) :
    Stage.wellFormed read.stored read.storedMap.anchors (f.map Fin.castSucc id id id) := by
  have anchors (a : ℕ) : read.storedMap.anchors.point a = B.point (read.storedMap.subsequence a) :=
    read.storedMap.exact_hit a
  obtain ⟨r₀, hr₀, domain⟩ := Metric.isOpen_iff.mp
    (read.stored 0).core.ordinaryDomain_open b (read.stored 0).core.ordinary_contains
  have room (a : ℕ) (t : Space n) (ht : t ∈ ball b r₀) :
      Fin.append t (packetFreeInput (read.storedMap.anchors.point a)) ∈ (read.stored 0).core.realDomain := by
    have free := (((read.stored 0).core.real_domain_product _).mp (read.storedMap.anchors.admissible a)).2
    apply ((read.stored 0).core.real_domain_product _).mpr
    simpa only [Fin.append_left, Fin.append_right, packetFreeInput] using And.intro (domain ht) free
  induction f with
  | base _ | ordinary _ | const _ | monomial _ => exact trivial
  | add _ _ h₁ h₂ => exact ⟨h₁ valid.1, h₂ valid.2⟩
  | mul _ _ h₁ h₂ => exact ⟨h₁ valid.1, h₂ valid.2⟩
  | deriv _ _ ih => exact ih valid
  | freeDeriv _ _ ih => exact ih valid
  | analytic s G U fs ih =>
    obtain ⟨openU, holomorphic, real, legal, bounded, z, inU, converge⟩ := valid
    refine ⟨openU, holomorphic, real, fun i => ih i (legal i), ?_, z, inU, ?_⟩
    · intro i
      obtain ⟨r, M, hr, hM, pay⟩ := bounded i
      refine ⟨min r r₀, M, lt_min hr hr₀, hM, ?_⟩
      filter_upwards [read.storedMap.strictMono.tendsto_atTop.eventually pay] with a ha t ht
      change |PacketFormula.value read.stored ((fs i).map Fin.castSucc id id id)
        (Fin.append t (packetFreeInput (read.storedMap.anchors.point a)))| ≤ M
      rw [read.stored_formula_value (fs i) (room a t (ball_subset_ball (min_le_right r r₀) ht)), anchors]
      exact ha t (ball_subset_ball (min_le_left r r₀) ht)
    · refine (converge.comp read.storedMap.strictMono.tendsto_atTop).congr fun a => ?_
      funext i
      change (PacketFormula.value Y (fs i) (B.point (read.storedMap.subsequence a)) : ℂ) =
        (PacketFormula.value read.stored ((fs i).map Fin.castSucc id id id) (read.storedMap.anchors.point a) : ℂ)
      rw [read.stored_formula_value (fs i) (read.storedMap.anchors.admissible a), anchors]

#print axioms stored_formula_value
#print axioms stored_formula_wellFormed

end Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading
