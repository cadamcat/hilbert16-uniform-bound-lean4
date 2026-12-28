import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Independent derivatives of retested expressions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {f : Space (D.n + D.k) → ℝ} {g : Space (E.n + E.k) → ℝ} {x : Space (D.n + D.k)}

/-- In a new independent direction the projection is constant.
This also gives the zero derivative for total functions. -/
theorem derivative_inserted (same : f =ᶠ[𝓝 x] g ∘ p.project)
    (j : Fin (D.n + D.k)) (fresh : j ∉ range p.position) :
    fderiv ℝ f x (Pi.single j 1) = 0 := by
  let L := coordinateSelector (𝕜 := ℝ) p.position
  rw [same.fderiv_eq, p.project_eq]
  have zero : L (Pi.single j 1) = 0 := by
    funext i
    exact Pi.single_eq_of_ne (show p.position i ≠ j from fun e => fresh ⟨i, e⟩) _
  by_cases diff : DifferentiableAt ℝ (g ∘ L) x
  · let v : Space (D.n + D.k) := Pi.single j 1
    let path := fun t : ℝ => x + t • v
    have line : HasDerivAt path v 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have atZero : DifferentiableAt ℝ (g ∘ L) (path 0) := by simpa [path] using diff
    have along := atZero.hasFDerivAt.comp_hasDerivAt (0 : ℝ) line
    have constant : (g ∘ L) ∘ path = fun _ => g (L x) := by
      funext t
      simp only [Function.comp_apply, path, map_add, map_smul, v, zero, smul_zero, add_zero]
    rw [constant, show path 0 = x from by simp [path]] at along
    exact along.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt diff]
    rfl

/-- Differentiate at the independent inputs before any graph substitution.
The entire derivative word uses the same coordinate embedding.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:264–281`. -/
theorem word_germ (same : f =ᶠ[𝓝 x] g ∘ p.project) (word : List (Fin (E.n + E.k))) :
    ambientJet (word.map p.position) f =ᶠ[𝓝 x] (ambientJet word g ∘ p.project) := by
  induction word with
  | nil => exact same
  | cons i rest ih =>
    filter_upwards [ih.eventually_nhds] with z hz
    exact p.derivative hz i

/-- Any derivative word containing a new independent coordinate
vanishes on the common room of a retained germ. -/
theorem word_inserted (same : f =ᶠ[𝓝 x] g ∘ p.project)
    (word : List (Fin (D.n + D.k))) (fresh : ∃ j ∈ word, j ∉ range p.position) :
    ambientJet word f =ᶠ[𝓝 x] (fun _ => 0) := by
  induction word with
  | nil => simp at fresh
  | cons i rest ih =>
    by_cases earlier : ∃ j ∈ rest, j ∉ range p.position
    · filter_upwards [(ih earlier).eventually_nhds] with z hz
      change fderiv ℝ (ambientJet rest f) z (Pi.single i 1) = 0
      change ambientJet rest f =ᶠ[𝓝 z] (fun _ => 0) at hz
      rw [hz.fderiv_eq, fderiv_const_apply]
      rfl
    have inserted : i ∉ range p.position := by
      obtain ⟨j, hj, hj'⟩ := fresh
      rcases List.mem_cons.mp hj with rfl | tail
      · exact hj'
      · exact (earlier ⟨j, tail, hj'⟩).elim
    have all : ∀ j ∈ rest, ∃ l, p.position l = j := by
      intro j hj
      by_contra absent
      exact earlier ⟨j, hj, absent⟩
    obtain ⟨w, hw⟩ : ∃ w, List.map p.position w = rest := by
      clear ih earlier fresh
      induction rest with
      | nil => exact ⟨[], rfl⟩
      | cons j ys step =>
        obtain ⟨l, rfl⟩ := all j List.mem_cons_self
        obtain ⟨xs, rfl⟩ := step (fun t ht => all t (List.mem_cons_of_mem _ ht))
        exact ⟨l :: xs, rfl⟩
    subst rest
    filter_upwards [(p.word_germ same w).eventually_nhds] with z hz
    exact p.derivative_inserted hz i inserted

/-- The formula may already contain ordinary and free derivatives
or previous normalization factors. -/
theorem formula_word (read : ∀ᶠ z in 𝓝 x, p.AtPoint z)
    (φ : PacketFormula (E.d + 1) E.n E.m E.k) (word : List (Fin (E.n + E.k))) :
    ambientJet (word.map p.position) (value D.slots (p.raise φ)) =ᶠ[𝓝 x]
      (ambientJet word (value E.slots φ) ∘ p.project) :=
  p.word_germ (p.formula_germ read φ) word

#print axioms derivative_inserted
#print axioms word_germ
#print axioms word_inserted
#print axioms formula_word

end Hilbert16.CleanRoom.ScheduledPreparedRetention
