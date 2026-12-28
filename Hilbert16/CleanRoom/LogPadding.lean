import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
/-! # The affine log remainder in the retained coordinates

An extra ordinary variable receives coefficient zero. Thus
the exponential on the enlarged tuple is the original
exponential after projection, even for complex arguments.
Source: `05-elimination.tex:103–115,138–155,254–269,310–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d l : ℕ}

namespace PacketFormula

def logOperation (c : ℝ) (a : Space n) (z : ComplexSpace n) : ℂ :=
  Complex.exp (-((c : ℂ) + ∑ j, (a j : ℂ) * z j))

def pad (σ : Fin n ↪ Fin l) (a : Space n) : Space l := by
  classical
  exact fun j => if used : j ∈ range σ then a used.choose else 0

theorem pad_apply (σ : Fin n ↪ Fin l) (a : Space n) (i : Fin n) :
    pad σ a (σ i) = a i := by
  have used : σ i ∈ range σ := ⟨i, rfl⟩
  rw [pad, dite_eq_left used, σ.injective used.choose_spec]

theorem pad_zero (σ : Fin n ↪ Fin l) (a : Space n)
    (j : Fin l) (unused : j ∉ range σ) :
    pad σ a j = 0 := by rw [pad, dite_eq_right unused]

theorem logOperation_pad (σ : Fin n ↪ Fin l) (c : ℝ)
    (a : Space n) (z : ComplexSpace l) :
    logOperation c (pad σ a) z = logOperation c a (z ∘ σ) := by
  have same : ∑ j, (pad σ a j : ℂ) * z j = ∑ i, (a i : ℂ) * (z ∘ σ) i := by
    have reduce : ∑ j ∈ Finset.univ.map σ, (pad σ a j : ℂ) * z j =
        ∑ j, (pad σ a j : ℂ) * z j := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ outside
      have unused : j ∉ range σ := by
        rintro ⟨i, rfl⟩
        exact outside (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [pad_zero σ a j unused, Complex.ofReal_zero, zero_mul]
    rw [← reduce, Finset.sum_map]
    simp only [pad_apply, Function.comp_apply]
  rw [logOperation, logOperation, same]

/-- The coefficients on the arguments determine the affine form. -/
theorem pad_logInputs (a : Space n) : pad (logInputs a).toEmbedding (a ∘ logInputs a) = a := by
  funext j
  by_cases used : j ∈ range (logInputs a)
  · obtain ⟨i, rfl⟩ := used
    exact pad_apply (logInputs a).toEmbedding (a ∘ logInputs a) i
  · rw [pad_zero _ _ j used]
    exact (not_not.mp fun ne => used ((logInputs_range a j).mpr ne)).symm

/-- Reading only the arguments with a nonzero coefficient does not change the
value, also at complex arguments. -/
theorem logOperation_inputs (c : ℝ) (a : Space n) (z : ComplexSpace n) :
    logOperation c (a ∘ logInputs a) (z ∘ logInputs a) = logOperation c a z := by
  have same := logOperation_pad (logInputs a).toEmbedding c (a ∘ logInputs a) z
  rw [pad_logInputs] at same
  exact same.symm

/-- The affine remainder read on all ordinary inputs and the affine remainder
read on the inputs with nonzero coefficient have the same value at every point,
for every reading of the scalars and the monomials, and both operations are
defined at all complex arguments.
Source: `05-elimination.tex:103–115,138–155`. -/
theorem logUnit_all_inputs (c : ℝ) (a : Space n) :
    (∀ (base : Fin d → Space (n+k) → ℝ) (scale : Space (n+k) → Space m),
      (logUnit c a : PacketFormula d n m k).eval base scale =
        (.analytic n (logOperation c a) univ (fun j => .ordinary j) : PacketFormula d n m k).eval base scale) ∧
    (∀ call ∈ (logUnit c a : PacketFormula d n m k).calls, call.room = univ) ∧
    ∀ call ∈ (.analytic n (logOperation c a) univ (fun j => .ordinary j) : PacketFormula d n m k).calls,
      call.room = univ := by
  have rooms {s : ℕ} (G : ComplexSpace s → ℂ) (f : Fin s → Fin n) :
      ∀ call ∈ (.analytic s G univ (fun j => .ordinary (f j)) : PacketFormula d n m k).calls,
        call.room = univ := by
    intro call mem
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨xs, inside, seen⟩ := List.mem_flatten.mp old
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp inside
      exact (List.not_mem_nil seen).elim
    · rw [List.mem_singleton.mp new]
  refine ⟨fun base scale => ?_, rooms _ _, rooms _ _⟩
  funext x
  exact congrArg Complex.re (logOperation_inputs c a fun i => (x (Fin.castAdd k i) : ℂ))

theorem pad_ne_zero (σ : Fin n ↪ Fin l) (a : Space n) (j : Fin l) :
    pad σ a j ≠ 0 ↔ ∃ i, a i ≠ 0 ∧ σ i = j := by
  constructor
  · intro ne
    by_cases used : j ∈ range σ
    · obtain ⟨i, rfl⟩ := used
      exact ⟨i, by rwa [pad_apply] at ne, rfl⟩
    · exact (ne (pad_zero σ a j used)).elim
  · rintro ⟨i, ne, rfl⟩
    rwa [pad_apply]

theorem logSupport_neg (a : Space n) : logSupport (-a) = logSupport a := by
  ext j
  rw [mem_logSupport, mem_logSupport, Pi.neg_apply, neg_ne_zero]

/-- On a chart which retains the inputs in their order the affine remainder is
the same operation on the retained inputs.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–115,254–269`. -/
theorem logUnit_pad (σ : Fin n ↪ Fin l) (mono : StrictMono σ) (c : ℝ) (a : Space n) :
    (logUnit c (pad σ a) : PacketFormula d l m k) =
      .analytic (logSupport a).card (logOperation c (a ∘ logInputs a)) Set.univ
        (fun j => .ordinary (σ (logInputs a j))) := by
  let f : Fin (logSupport a).card ↪o Fin l :=
    OrderEmbedding.ofStrictMono (σ ∘ logInputs a) (mono.comp (logInputs a).strictMono)
  have range (j : Fin l) : j ∈ Set.range f ↔ pad σ a j ≠ 0 := by
    rw [pad_ne_zero]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨logInputs a i, (logInputs_range a _).mp ⟨i, rfl⟩, rfl⟩
    · rintro ⟨i, ne, rfl⟩
      obtain ⟨t, rfl⟩ := (logInputs_range a i).mpr ne
      exact ⟨t, rfl⟩
  rw [logUnit_of_inputs c (pad σ a) f range]
  have coefficient (j : Fin (logSupport a).card) : pad σ a (f j) = a (logInputs a j) :=
    pad_apply σ a _
  simp only [coefficient]
  rfl

/-- The literal retest of an affine remainder is the affine remainder with zero
coefficients at the new inputs.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–115,254–269`. -/
theorem logUnit_map {D M K : ℕ} (s : Fin d → Fin D) (σ : Fin n ↪ Fin l) (mono : StrictMono σ)
    (g : Fin k → Fin K) (z : Space m → Space M) (c : ℝ) (a : Space n) :
    (logUnit c a : PacketFormula d n m k).map s σ g z = logUnit c (pad σ a) := by
  rw [logUnit_pad σ mono]
  rfl

theorem log_calls (c : ℝ) (a : Space n) :
    (logUnit (d := d) (m := m) (k := k) c a).calls =
      [⟨(logSupport a).card, logOperation c (a ∘ logInputs a), Set.univ,
        fun i => .ordinary (logInputs a i)⟩] := by
  have empty : (List.ofFn fun _ : Fin (logSupport a).card =>
      ([] : List (AnalyticCall d n m k))).flatten = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    obtain ⟨xs, mem, seen⟩ := List.mem_flatten.mp h
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp mem
    cases seen
  simp only [logUnit, calls, empty, List.nil_append]
  rfl

end PacketFormula

variable {T : Type} {e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}
  {p : CommonInputs U E e}

def CommonInputs.logEmbedding (p : CommonInputs U E e) (keep : p.retains) :
    Fin U.n ↪o Fin E.n :=
  OrderEmbedding.ofStrictMono p.ordinary (by
    intro i j lt
    change (p.ordinary i).val < (p.ordinary j).val
    rw [keep, keep]
    exact Nat.add_lt_add_left lt _)

theorem CommonInputs.retained_mono (p : CommonInputs U E e) (keep : p.retains) :
    StrictMono p.ordinary := (p.logEmbedding keep).strictMono

theorem Endpoint.projected_log (p : CommonInputs U E e) (c : ℝ) (a : Space U.n) :
    E.history.value (.analytic (PacketFormula.logSupport a).card
      (PacketFormula.logOperation c (a ∘ PacketFormula.logInputs a)) univ
      (fun i => .ordinary (p.ordinary (PacketFormula.logInputs a i)))) =
      E.history.value (.logUnit c (PacketFormula.pad p.ordinary a)) := by
  funext x
  let z : ComplexSpace E.n := fun i => (x (Fin.castAdd E.k i) : ℂ)
  exact congrArg Complex.re ((PacketFormula.logOperation_inputs c a (z ∘ p.ordinary)).trans
    ((PacketFormula.logOperation_pad p.ordinary c a z).symm.trans
      (PacketFormula.logOperation_inputs c (PacketFormula.pad p.ordinary a) z).symm))

#print axioms PacketFormula.pad_apply
#print axioms PacketFormula.pad_zero
#print axioms PacketFormula.logOperation_pad
#print axioms PacketFormula.logOperation_inputs
#print axioms PacketFormula.logUnit_all_inputs
#print axioms PacketFormula.logUnit_pad
#print axioms PacketFormula.logUnit_map
#print axioms PacketFormula.log_calls
#print axioms Endpoint.projected_log

end Hilbert16.CleanRoom
