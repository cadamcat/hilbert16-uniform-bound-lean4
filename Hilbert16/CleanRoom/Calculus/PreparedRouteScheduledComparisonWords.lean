import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
/-! # The independent derivative words of a matched calculation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}

/-- Comparison includes all independent partial derivatives, even in
directions held fixed when selecting the set of evaluation points. -/
def AllWords (x : Space (D.n + D.k)) (f : Space (D.n + D.k) → ℝ)
    (g : Space (E.n + E.k) → ℝ) : Prop :=
  (∀ w, ambientJet (List.map p.position w) f =ᶠ[𝓝 x] (ambientJet w g ∘ p.project)) ∧
  ∀ w, (∃ i ∈ w, i ∉ range p.position) → ambientJet w f =ᶠ[𝓝 x] (fun _ => 0)

theorem allWords_of_germ {x : Space (D.n + D.k)} {f : Space (D.n + D.k) → ℝ}
    {g : Space (E.n + E.k) → ℝ} (h : f =ᶠ[𝓝 x] g ∘ p.project) : p.AllWords x f g :=
  ⟨p.word_germ h, p.word_inserted h⟩

/-- All expressions at the current stage, all physical outputs and
all retained scales use the same open component. No word cutoff is
needed to select this common domain.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,410–435`. -/
theorem current_words (same : p.SameStage sub compare) :
    ∀ᶠ a in atTop, ∀ x ∈ p.component a,
      (∀ φ, p.AllWords x (value D.slots (p.raise φ)) (value E.slots φ)) ∧
      (∀ i, p.AllWords x (fun y => D.field.scale y (p.node i)) (fun y => E.field.scale y i)) ∧
      ∀ j, p.AllWords x (fun y => D.chain.rootMap.map y j) (fun y => E.chain.rootMap.map y j) := by
  filter_upwards [p.component_readings same] with a all x hx
  have room := all x hx
  refine ⟨fun φ => p.allWords_of_germ (p.formula_germ room φ), ?_, ?_⟩
  · exact fun i => p.allWords_of_germ (room.mono fun _ hy => hy.scale i)
  · exact fun j => p.allWords_of_germ (room.mono fun _ hy => congrFun hy.map j)

/-- Pull each earlier input back to the final independent coordinates
before differentiating. Its germ at the chosen sample extends through
the very component used by all the final formulas.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,319–332,410–435`. -/
theorem suffix_words (same : p.SameStage sub compare)
    {U : ScheduledPreparedPosition source (E.n + E.k)} {V : ScheduledPreparedPosition source (D.n + D.k)}
    (old : U ∈ E.path) (new : V ∈ D.path) (g : ScheduledPreparedRetention U.before V.before)
    (read : ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (D.anchors.point a), g.project (V.input x) = U.input (p.project x)) :
    ∀ᶠ a in atTop, ∀ x ∈ p.component a, ∀ j,
      p.AllWords x (fun y => g.project (V.input y) j) (fun y => U.input y j) := by
  filter_upwards [read, p.component_anchor same] with a germ here
  have left : AnalyticOnNhd ℝ (g.project ∘ V.input) (p.component a) := fun y hy =>
    (g.project_analytic _).comp (D.position_analytic new y (p.component_domain a hy).1)
  have right : AnalyticOnNhd ℝ (U.input ∘ p.project) (p.component a) := fun y hy =>
    (E.position_analytic old _ (p.component_domain a hy).2).comp (p.project_analytic y)
  have on := left.eqOn_of_preconnected_of_eventuallyEq right (p.component_preconnected a) here germ
  intro x hx j
  have near : ∀ᶠ z in 𝓝 x, z ∈ p.component a := (p.component_open a).mem_nhds hx
  exact p.allWords_of_germ (near.mono fun _ hy => congrFun (on hy) j)

#print axioms allWords_of_germ
#print axioms current_words
#print axioms suffix_words

end Hilbert16.CleanRoom.ScheduledPreparedRetention
