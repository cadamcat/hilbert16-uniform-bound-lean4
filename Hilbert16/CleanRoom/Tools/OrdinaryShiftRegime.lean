import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.RoomSteps
import Hilbert16.EliminationCharts.PacketPerturbationRegimes
import Hilbert16.EliminationCharts.PacketPerturbations
/-! # Regimes after a vanishing displacement

A vanishing displacement of a regime which lies eventually in the real domain
carries an actual regime along a further selection. Its ordinary inputs approach
the base, so it lies eventually in the real domain once its free inputs lie in
the free domain. This holds when the displacement vanishes on the free inputs,
and on a chart which keeps the tube of its added free inputs it holds when the
displaced free inputs stay in the initial room and keep the old admission.
Finitely many such displacements, each of a regime of its own chart, have one
common selection.
Source: `02-flags.tex:197–247`; `05-elimination.tex:254–269,936–941`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

section Packet

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {x : ℕ → Space (n + k)}

/-- A vanishing displacement of a regime which lies eventually in the real domain
is a regime along a further selection. -/
theorem regimeAt_of_vanishing (r : RegimeAt K x) (y : ℕ → Space (n + k))
    (close : Tendsto (fun a => y a - x a) atTop (𝓝 0))
    (inside : ∀ᶠ a in atTop, y a ∈ K.realDomain) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt K (y ∘ s) := by
  obtain ⟨A, rfl⟩ := r
  obtain ⟨N, inside⟩ := eventually_atTop.mp inside
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have closeT : Tendsto (fun a => (y ∘ t) a - (reindex A t ht).point a) atTop (𝓝 0) :=
    close.comp (tendsto_add_atTop_nat N)
  obtain ⟨s, hs, B, hB⟩ := Hilbert16.EliminationCharts.packet_perturbation_regime
    (reindex A t ht) (y ∘ t) (fun a => inside _ (Nat.le_add_left _ _)) closeT
  exact ⟨t ∘ s, ht.comp hs, B, funext hB⟩

#print axioms regimeAt_of_vanishing

/-- A vanishing displacement of a regime lies eventually in the real domain once
its free inputs lie eventually in the free domain. -/
theorem eventually_realDomain_of_free (r : RegimeAt K x) (y : ℕ → Space (n + k))
    (close : Tendsto (fun a => y a - x a) atTop (𝓝 0))
    (free : ∀ᶠ a in atTop, (fun j : Fin k => y a (Fin.natAdd n j)) ∈ K.freeDomain) :
    ∀ᶠ a in atTop, y a ∈ K.realDomain := by
  obtain ⟨A, rfl⟩ := r
  have ordinary := Hilbert16.EliminationCharts.packet_perturbation_ordinary A y close
  filter_upwards [ordinary.eventually (K.ordinaryDomain_open.mem_nhds K.ordinary_contains), free]
    with a ha hf
  exact (K.real_domain_product _).mpr ⟨ha, hf⟩

#print axioms eventually_realDomain_of_free

/-- A vanishing displacement of the ordinary inputs of a regime alone is again a
regime along a further selection. -/
theorem regimeAt_of_ordinary_shift (r : RegimeAt K x)
    (shift : ℕ → Space (n + k)) (small : Tendsto shift atTop (𝓝 0))
    (free : ∀ a (j : Fin k), shift a (Fin.natAdd n j) = 0) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt K (fun a => x (s a) + shift (s a)) := by
  obtain ⟨A, rfl⟩ := r
  have close : Tendsto (fun a => (A.point a + shift a) - A.point a) atTop (𝓝 0) := by
    simpa only [add_sub_cancel_left] using small
  refine regimeAt_of_vanishing ⟨A, rfl⟩ (fun a => A.point a + shift a) close
    (eventually_realDomain_of_free ⟨A, rfl⟩ _ close (Eventually.of_forall fun a => ?_))
  simp only [Pi.add_apply, free a, add_zero]
  exact ((K.real_domain_product _).mp (A.admissible a)).2

#print axioms regimeAt_of_ordinary_shift

/-- On a chart which keeps the tube of its added free inputs, a vanishing
displacement whose free inputs stay in the initial room and keep the old
admission is a regime along a further selection. -/
theorem regimeAt_of_tube (r : RegimeAt K x) {J : Set (Space k)} {old : Space k → Prop}
    (tube : TubeKept J old K) (y : ℕ → Space (n + k))
    (close : Tendsto (fun a => y a - x a) atTop (𝓝 0))
    (room : ∀ᶠ a in atTop, (fun j : Fin k => y a (Fin.natAdd n j)) ∈ J)
    (kept : ∀ᶠ a in atTop, old (fun j : Fin k => y a (Fin.natAdd n j))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt K (y ∘ s) := by
  refine regimeAt_of_vanishing r y close (eventually_realDomain_of_free r y close ?_)
  obtain ⟨A, rfl⟩ := r
  have near : ∀ᶠ a in atTop, ∀ j : Fin k,
      |y a (Fin.natAdd n j) - A.point a (Fin.natAdd n j)| ≤ 1 := by
    apply eventually_all.mpr
    intro j
    have h : Tendsto (fun a => y a (Fin.natAdd n j) - A.point a (Fin.natAdd n j)) atTop (𝓝 0) :=
      tendsto_pi_nhds.mp close _
    exact (h.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))).mono fun _ h => h.le
  filter_upwards [tube A 1, near, room, kept] with a hT hn hr ha
  exact hT _ hr hn ha

#print axioms regimeAt_of_tube

end Packet

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Vanishing displacements of regimes on finitely many endpoints, such as the
chronological prefixes of one endpoint, which lie eventually in their real
domains, are regimes along one common further selection. -/
theorem common_vanishing_regimes (Z : ℕ → Endpoint source) (L : ℕ)
    (x y : ∀ j, ℕ → Space ((Z j).n + (Z j).k)) (r : ∀ j ≤ L, RegimeAt (Z j).field.core (x j))
    (close : ∀ j ≤ L, Tendsto (fun a => y j a - x j a) atTop (𝓝 0))
    (inside : ∀ j ≤ L, ∀ᶠ a in atTop, y j a ∈ (Z j).field.core.realDomain) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j ≤ L, RegimeAt (Z j).field.core (y j ∘ s) := by
  induction L with
  | zero =>
    obtain ⟨s, hs, reg⟩ := regimeAt_of_vanishing (r 0 le_rfl) (y 0) (close 0 le_rfl)
      (inside 0 le_rfl)
    refine ⟨s, hs, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact reg
  | succ L ih =>
    obtain ⟨s, hs, earlier⟩ := ih (fun j hj => r j (by omega)) (fun j hj => close j (by omega))
      (fun j hj => inside j (by omega))
    obtain ⟨B, hB⟩ := r (L+1) le_rfl
    obtain ⟨u, hu, last⟩ := regimeAt_of_vanishing (x := x (L+1) ∘ s)
      ⟨reindex B s hs, congrArg (· ∘ s) hB⟩ (y (L+1) ∘ s)
      ((close (L+1) le_rfl).comp hs.tendsto_atTop)
      (hs.tendsto_atTop.eventually (inside (L+1) le_rfl))
    refine ⟨s ∘ u, hs.comp hu, fun j hj => ?_⟩
    by_cases le : j ≤ L
    · obtain ⟨W, hW⟩ := earlier j le
      exact ⟨reindex W u hu, congrArg (· ∘ u) hW⟩
    · obtain rfl : j = L+1 := by omega
      exact last

#print axioms common_vanishing_regimes

end Hilbert16.CleanRoom
