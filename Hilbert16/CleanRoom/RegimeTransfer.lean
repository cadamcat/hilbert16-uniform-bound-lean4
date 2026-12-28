import Hilbert16.Blueprint.FlagCalculus.BackgroundReevaluation
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.FlagSequences.BackgroundStability
import Hilbert16.PositivePackets.Pending.FixedOrdinaryRegimeTargets
/-! # Saturated anchors after a change of ordinary variables -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open private Hilbert16.PositivePackets.exists_heightSeparated_subsequence
  Hilbert16.PositivePackets.bounded_background_saturation_cut
  from Hilbert16.PositivePackets.Pending.FixedOrdinaryRegimeTargets

variable {T S : Type} {m k n l : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {C : PacketCore T F n b} {D : PacketCore S F l c}

private theorem background_bound (C : PacketCore T F n b) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ C.realDomain, ∀ i, |C.realBackgroundFunction x i| ≤ M := by
  obtain ⟨M,hM,bound⟩ := C.real_background_bounded
  refine ⟨M,hM,fun x hx i => ?_⟩
  have est := bound x hx i
  rw [C.realBackground_identity] at est
  simpa only [Complex.norm_real,Real.norm_eq_abs] using est

private theorem scale_equation (A : PacketRegimeWitness C) (y : Space (l + k))
    (hy : y ∈ D.realDomain) (a : ℕ)
    (free : ∀ i, y (Fin.natAdd l i) = A.point a (Fin.natAdd n i)) :
    D.realScaleFunction y =
      A.flag.backgroundVariation.scale a (D.realBackgroundFunction y) := by
  apply A.flag.backgroundVariation.unique_scales
  · intro j
    rw [D.realScale_identity y hy j]
    exact Real.exp_pos _
  · intro i
    rw [Target.independent D y hy i,free i, ← Target.independent C _ (A.admissible a),
      C.realScale_identity _ (A.admissible a),A.flag_scale]
  · exact Target.dependent D y hy

/-- All free inputs stay at their old values. Recalculate the
backgrounds at the new independent points, select a common
subsequence, and transfer the saturated cut on that subsequence.
Source: `02-flags.tex:192–259`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:35–58,710–748`. -/
theorem regimeAt_of_free (A : PacketRegimeWitness C) (D : PacketCore S F l c)
    (x : ℕ → Space (l + k)) (inside : ∀ a, x a ∈ D.realDomain)
    (ord : Tendsto (fun a i => x a (Fin.castAdd k i)) atTop (𝓝 c))
    (free : ∀ a i, x a (Fin.natAdd l i) = A.point a (Fin.natAdd n i)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt D (x ∘ s) := by
  let v := D.realBackgroundFunction ∘ x
  let u := D.realScaleFunction ∘ x
  obtain ⟨M₁,pos₁,oldBound⟩ := background_bound C
  obtain ⟨M₂,pos₂,newBound⟩ := background_bound D
  let M := max M₁ M₂
  have pos : 0 ≤ M := pos₂.le.trans (le_max_right _ _)
  have bound (a : ℕ) (i : Fin m) : |v a i| ≤ M :=
    (newBound (x a) (inside a) i).trans (le_max_right _ _)
  have compact (a : ℕ) : v a ∈ Metric.closedBall 0 M := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg pos]
    exact fun i => by rw [Real.norm_eq_abs]; exact bound a i
  obtain ⟨limit,_,s,grow,converges⟩ := (isCompact_closedBall (0 : Space m) M).tendsto_subseq compact
  have samples : Tendsto (fun a : ℕ => (a,v a)) atTop (backgroundVariationFilter m M) :=
    tendsto_id.prodMk (tendsto_principal.mpr (Eventually.of_forall bound))
  have eq (a : ℕ) : u a = A.flag.backgroundVariation.scale a (v a) :=
    scale_equation A _ (inside a) a (free a)
  obtain ⟨stable⟩ := Hilbert16.Blueprint.Packages.flag_bounded_background_stability_proof
    A.flag A.flag_saturated A.flag.backgroundVariation
  have div (i : Fin m) : Tendsto (fun a => u a i) atTop atTop := by
    simpa only [Function.comp_def, ← eq] using (stable.divergent M pos i).comp samples
  have sep (i j : Fin m) (lt : i < j) : Tendsto (fun a => u a j / u a i) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← eq] using (stable.separated M pos i j lt).comp samples
  let raw : FlagSequence F := {
    scale := u ∘ s
    positive := fun a i => by
      change 0 < D.realScaleFunction (x (s a)) i
      rw [D.realScale_identity _ (inside _)]
      exact Real.exp_pos _
    diverges := fun i => (div i).comp grow.tendsto_atTop
    hierarchy := fun i j lt => (sep i j lt).comp grow.tendsto_atTop
    background := v ∘ s
    backgroundLimit := limit
    background_converges := converges
    exact_dependency := fun a => Target.dependent D _ (inside (s a)) }
  obtain ⟨t,mono,heights⟩ := Hilbert16.PositivePackets.exists_heightSeparated_subsequence raw
  let sub := s ∘ t
  have strict : StrictMono sub := grow.comp mono
  let old := reindex A sub strict
  let new := raw.reindex t mono
  have anchorBound (a : ℕ) (i : Fin m) : |old.flag.background a i| ≤ M := by
    rw [old.flag_background, C.realBackground_identity, Complex.ofReal_re]
    exact (oldBound _ (old.admissible a) i).trans (le_max_left _ _)
  have reevaluate (a : ℕ) :
      new.scale a = old.flag.backgroundVariation.scale a (new.background a) :=
    scale_equation old (x (sub a)) (inside _) a (free _)
  obtain ⟨stable'⟩ := Hilbert16.Blueprint.Packages.flag_bounded_background_stability_proof
    old.flag old.flag_saturated old.flag.backgroundVariation
  have sat : Saturated new := ⟨heights, Hilbert16.PositivePackets.bounded_background_saturation_cut old.flag
    old.flag_saturated old.flag.backgroundVariation stable' new M pos anchorBound
    (fun a => bound (sub a)) reevaluate⟩
  refine ⟨sub,strict,⟨x ∘ sub,fun a => inside _,ord.comp strict.tendsto_atTop,new,sat,?_,?_⟩,rfl⟩
  · exact fun a i => D.realScale_identity _ (inside (sub a)) i
  · intro a i
    rw [D.realBackground_identity, Complex.ofReal_re]
    rfl

#print axioms regimeAt_of_free

end Hilbert16.CleanRoom
