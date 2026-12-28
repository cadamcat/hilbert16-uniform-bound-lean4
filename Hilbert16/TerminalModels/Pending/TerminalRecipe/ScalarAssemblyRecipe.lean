import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalRecords.PrimitiveTransport
import Hilbert16.TerminalRecords.TerminalCommonFlagPackets
/-! # Retaining the finite recipe through scalar anchor assembly -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The common system keeps the original fields and recipe context when
its reference is shifted. These identities also retain the original raw
operands for subsequent primitive-source arguments.
Source: `11-counting.tex:838–879,911–923`. -/
structure ScalarAssemblyRecipeData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (N : Hilbert16.RawPackets.ScalarNormalizationData source) where
  system : CommonFlagPacketSystem T
  scaleCount : system.scaleCount = source.scaleCount
  freeCount : system.freeCount = source.freeCount
  ordinaryCount : system.ordinaryCount = source.ordinaryCount
  signature : HEq system.signature source.signature
  point : HEq system.point source.point
  tag : system.Tag = source.Tag
  raw : HEq system.raw source.raw
  normalized : HEq system.normalized N.normalized
  exponent : HEq system.exponent N.exponent
  scalar : HEq system.scalar N.scalar
  map : HEq system.map source.map
  context : RealPacketField system.Tag system.signature system.ordinaryCount system.point
  context_eq : HEq context source.context
  recipe : ResidualScalarRecipe context system.raw system.normalized system.exponent system.scalar

/- Proof sketch. Retain the concrete output of RawPackets.scalar_assembly.
Its tail shift changes only the real flag coordinates, call input transport,
reference/subsequence and recovery anchors. Its first parameters, raw family,
normalized family, exponents and scalar are literal source and N fields.
Repeat that actual construction and return the same source.context and recipe
with its output. All identity fields are reflexivity, and the recipe indices
agree definitionally. Do not identify a later unrelated existential choice.
Source: `11-counting.tex:872–879,911–923`; `02-flags.tex:92–188`. -/
/-- Assemble the common system and retain the finite normalization and
squares recipe on that same system's original raw and scalar fields. Keep the
cofinal shift of the original reference sequence as well.
Source: `02-flags.tex:92–188`, `11-counting.tex:872–879,911–923`. -/
theorem exists_scalarAssembly_recipe_on_tail {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (N : Hilbert16.RawPackets.ScalarNormalizationData source)
    (recipe : ResidualScalarRecipe source.context source.raw N.normalized N.exponent N.scalar) :
    ∃ D : ScalarAssemblyRecipeData source N,
      ∃ s : ℕ → ℕ, StrictMono s ∧
        HEq D.system.anchors.point (fun q => source.coordinates.reference (s q)) := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp N.scalar_flag.covered
  set sub : ℕ → ℕ := fun q => q + N₀
  have hsubmono : StrictMono sub := by
    intro x y hxy
    show x + N₀ < y + N₀
    omega
  have hshiftT : Tendsto sub atTop atTop := hsubmono.tendsto_atTop
  obtain ⟨B, hBsat, hBscale, hBbg, hBlim⟩ :=
    Hilbert16.TerminalRecords.shiftedFlag_proof source.coordinates.flag
      source.coordinates.flag_saturated N₀
  set C' : RealFlagCoordinates source.signature source.ordinaryCount source.point :=
    ⟨source.coordinates.ordinaryDomain, source.coordinates.ordinary_open,
    source.coordinates.ordinary_contains, source.coordinates.freeDomain,
    source.coordinates.free_open, source.coordinates.scale,
    source.coordinates.scale_analytic,
    source.coordinates.background, source.coordinates.background_analytic,
    source.coordinates.backgroundBound,
    source.coordinates.backgroundBound_positive,
    source.coordinates.background_bounded, source.coordinates.positive,
    source.coordinates.free_identity, source.coordinates.dependency,
    (fun q => source.coordinates.reference (q + N₀)),
    (fun q => source.coordinates.reference_ordinary (q + N₀)),
    (fun q => source.coordinates.reference_free (q + N₀)),
    (source.coordinates.ordinary_limit.comp hshiftT),
    B, hBsat,
    (fun q => (hBscale q).trans (source.coordinates.reference_scale (q + N₀))),
    (fun q => (hBbg q).trans
      (source.coordinates.reference_background (q + N₀)))⟩
  have hRef : ∀ q, C'.reference q = source.coordinates.reference (sub q) :=
    fun q => rfl
  have hCov : ∀ q, C'.reference q ∈ N.scalar.core.realDomain := by
    intro q
    show source.coordinates.reference (q + N₀) ∈ N.scalar.core.realDomain
    exact hN₀ _ (by omega)
  have hOrd : C'.ordinaryDomain = source.coordinates.ordinaryDomain := rfl
  have hFree : C'.freeDomain = source.coordinates.freeDomain := rfl
  have hScale : C'.scale = source.coordinates.scale := rfl
  have hBg : C'.background = source.coordinates.background := rfl
  have hDom : C'.domain = source.coordinates.domain := by
    simp only [RealFlagCoordinates.domain, hOrd, hFree]
  have hrawDom : ∀ j, (source.raw j).core.realDomain ⊆ C'.domain := by
    intro j
    rw [hDom]
    exact (source.raw_flag j).domain
  have hrawCov : ∀ (j : Fin T.equationCount),
      ∀ᶠ q in atTop, C'.reference q ∈ (source.raw j).core.realDomain := by
    intro j
    exact Filter.Eventually.of_forall
      (fun q => N.raw_room j (N.scalar_room j (hCov q)))
  have hnormCov : ∀ (j : Fin T.equationCount),
      ∀ᶠ q in atTop, C'.reference q ∈ (N.normalized j).core.realDomain := by
    intro j
    exact Filter.Eventually.of_forall (fun q => N.scalar_room j (hCov q))
  have hscDom : N.scalar.core.realDomain ⊆ C'.domain := by
    rw [hDom]
    exact N.scalar_flag.domain
  have hscCov : ∀ᶠ q in atTop, C'.reference q ∈ N.scalar.core.realDomain :=
    Filter.Eventually.of_forall hCov
  have hinput : ∀ j, Nonempty (TerminalCallFlagInput (T.call j) C' source.map) := by
    intro j
    cases hj : source.input j with
    | ordinary arguments analytic identity room room_open admitted extension
        extension_analytic extension_identity =>
      refine ⟨.ordinary arguments (by simpa [hOrd] using analytic) ?_ room
        room_open ?_ extension extension_analytic extension_identity⟩
      · intro x hx
        exact identity x (by simpa [hDom] using hx)
      · intro t ht
        exact admitted t (by simpa [hOrd] using ht)
    | primitive A identity =>
      obtain ⟨A', hArgs⟩ :=
        Hilbert16.TerminalRecords.primitiveMapTransport_proof
          (T.call j).primitive.model source.coordinates C' sub N₀ rfl
          hOrd hScale hRef hDom hshiftT A
      refine ⟨.primitive A' ?_⟩
      intro x hx
      rw [hArgs]
      exact identity x (by simpa [hDom] using hx)
  have input' : ∀ j, TerminalCallFlagInput (T.call j) C' source.map :=
    fun j => Classical.choice (hinput j)
  have hAdmC : ∀ q, C'.reference q ∈ N.scalar.core.realDomain := hCov
  have hFlagScale : ∀ (q : ℕ) (i : Fin source.scaleCount),
      C'.flag.scale q i =
        Real.exp
          (N.scalar.core.realLogarithm (C'.reference q) (hAdmC q) i).value.re := by
    intro q i
    have h1 := C'.reference_scale q
    have h2 := N.scalar_flag.scales (C'.reference q) (hAdmC q)
    have h3 : N.scalar.scale (C'.reference q) i =
        Real.exp
          (N.scalar.core.realLogarithm (C'.reference q) (hAdmC q) i).value.re := by
      simp only [RealPacketField.scale, dif_pos (hAdmC q)]
    have h2' : N.scalar.scale (C'.reference q) = C'.scale (C'.reference q) := by
      rw [hScale]
      exact h2
    rw [h1, ← congrFun h2' i, h3]
  have hFlagBg : ∀ (q : ℕ) (i : Fin source.scaleCount),
      C'.flag.background q i =
        (N.scalar.core.realBackground (C'.reference q) (hAdmC q) i).value.re := by
    intro q i
    have h1 := C'.reference_background q
    have h2 := N.scalar_flag.backgrounds (C'.reference q) (hAdmC q) i
    have h3 : ((C'.background
        (fun k => C'.reference q (Fin.castAdd source.freeCount k)) i : ℂ)).re =
        C'.background (fun k => C'.reference q (Fin.castAdd source.freeCount k)) i := by
      simp
    rw [h1]
    have h4 := congrArg Complex.re h2
    rw [hBg] at h4
    simpa [h3] using h4.symm
  let anchors : PacketRegimeWitness N.scalar.core :=
    ⟨C'.reference, hAdmC, C'.ordinary_limit, C'.flag, C'.flag_saturated,
      hFlagScale, hFlagBg⟩
  have hmapCont : ContinuousOn source.map C'.domain := by
    simpa [hDom] using source.map_continuous
  have hsubMono : StrictMono (source.subsequence ∘ sub) :=
    source.strictMono.comp hsubmono
  have hhit : ∀ q, source.map (anchors.point q) =
      Fin.append (sequence (T.subsequence ((source.subsequence ∘ sub) q)))
        (T.graph.branch
          (sequence (T.subsequence ((source.subsequence ∘ sub) q)))) := by
    intro q
    show source.map (C'.reference q) = _
    rw [hRef q]
    exact source.hit (sub q)
  exact ⟨⟨{
    scaleCount := source.scaleCount
    freeCount := source.freeCount
    ordinaryCount := source.ordinaryCount
    signature := source.signature
    point := source.point
    coordinates := C'
    Tag := source.Tag
    raw := source.raw
    raw_flag := fun j => by
      refine ⟨hrawDom j, ?_, ?_, hrawCov j⟩
      · intro x hx
        have h := (source.raw_flag j).scales x hx
        rw [hScale]
        simpa using h
      · intro x hx i
        have h := (source.raw_flag j).backgrounds x hx i
        rw [hBg]
        simpa using h
    map := source.map
    map_continuous := hmapCont
    input := input'
    selected := source.selected
    selected_open := source.selected_open
    reference_selected := fun q => by
      rw [hRef q]
      exact source.reference_selected (sub q)
    raw_identity := source.raw_identity
    normalized := N.normalized
    exponent := N.exponent
    positive := N.positive
    normalized_flag := fun j => by
      refine ⟨?_, ?_, ?_, hnormCov j⟩
      · rw [hDom]
        exact (N.normalized_flag j).domain
      · intro x hx
        have h := (N.normalized_flag j).scales x hx
        rw [hScale]
        simpa using h
      · intro x hx i
        have h := (N.normalized_flag j).backgrounds x hx i
        rw [hBg]
        simpa using h
    raw_room := N.raw_room
    normalization := N.normalization
    scalar := N.scalar
    scalar_flag := by
      refine ⟨hscDom, ?_, ?_, hscCov⟩
      · intro x hx
        have h := N.scalar_flag.scales x hx
        rw [hScale]
        simpa using h
      · intro x hx i
        have h := N.scalar_flag.backgrounds x hx i
        rw [hBg]
        simpa using h
    scalar_positive := N.scalar_positive
    scalar_room := N.scalar_room
    sum_squares := N.sum_squares
    target_room := N.scalar_target
    anchors := anchors
    reference := fun q => rfl
    subsequence := source.subsequence ∘ sub
    strictMono := hsubMono
    hit := hhit
    retainedFree := source.retainedFree
    recover := fun q => source.recover (sub q)
    free_recovery := fun q => by
      have hsrc := source.free_recovery (sub q)
      rw [← hRef q] at hsrc
      refine hsrc.mono fun x hsrc hx hs hx0 => ?_
      have hxN : ∀ j, x ∈ (N.normalized j).core.realDomain :=
        fun j => N.scalar_room j hx
      have hsum : ∑ j, (N.normalized j).value x ^ 2 = 0 := by
        rw [← N.sum_squares x hx, hx0]
      have hnorm_zero : ∀ j, (N.normalized j).value x = 0 :=
        (Hilbert16.RawPackets.sum_squares_eq_zero_iff _).mp hsum
      have hxRawDom : ∀ j, x ∈ (source.raw j).core.realDomain :=
        fun j => N.raw_room j (hxN j)
      have hraw_zero : ∀ j, (source.raw j).value x = 0 := by
        intro j
        rw [N.normalization j x (hxN j), hnorm_zero j, mul_zero]
      have hxCtx : x ∈ source.context.core.realDomain :=
        N.scalar_context_subset hx
      exact hsrc hxCtx hs (fun j => ⟨hxRawDom j, hraw_zero j⟩)
  }, rfl, rfl, rfl, HEq.rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl,
    HEq.rfl, source.context, HEq.rfl, recipe⟩, sub, hsubmono, HEq.rfl⟩

/-- Assemble the common system and retain the finite normalization and
squares recipe on that same system's original raw and scalar fields.
Source: `11-counting.tex:872–879,911–923`. -/
theorem exists_scalarAssembly_recipe {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (N : Hilbert16.RawPackets.ScalarNormalizationData source)
    (recipe : ResidualScalarRecipe source.context source.raw N.normalized N.exponent N.scalar) :
    Nonempty (ScalarAssemblyRecipeData source N) := by
  obtain ⟨D, _⟩ := exists_scalarAssembly_recipe_on_tail source N recipe
  exact ⟨D⟩

end Hilbert16.TerminalModels.TerminalRecipe
