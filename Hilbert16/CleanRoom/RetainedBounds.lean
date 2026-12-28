import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
/-! # The common ordinary ball for retesting a formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.FlagSequences

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}

namespace SameStage

/-- At every old free anchor in the retained tail, there is a fixed
ordinary ball of coincidence. The free radii may depend on the anchor.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:256–269`. -/
theorem room (h : p.SameStage sub) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x : Space (D.n + D.k),
      dist (D.field.ordinaryInput x) D.b < r →
      D.field.freeInput x = D.field.freeInput (D.anchors.point a) →
      ∀ᶠ y in 𝓝 x, p.matchesAt y := by
  obtain ⟨r, hr, ready⟩ := h.2.2.2.1
  refine ⟨r, hr, ?_⟩
  filter_upwards [ready] with a ha x ht hw
  obtain ⟨ε, hε, hroom⟩ := ha
  have ord : Continuous D.field.ordinaryInput :=
    (coordinateSelector (𝕜 := ℝ) (Fin.castAdd D.k : Fin D.n → Fin (D.n + D.k))).continuous
  have free : Continuous D.field.freeInput :=
    (coordinateSelector (𝕜 := ℝ) (Fin.natAdd D.n : Fin D.k → Fin (D.n + D.k))).continuous
  have ho := (ord.tendsto x).eventually (isOpen_ball.mem_nhds (mem_ball.mpr ht))
  have hf := (free.tendsto x).eventually (ball_mem_nhds _ hε)
  filter_upwards [ho, hf] with y h1 h2
  exact (hroom y h1 (hw ▸ (mem_ball.mp h2))).2.2.2

theorem germs (h : p.SameStage sub) :
    ∀ᶠ a in atTop, ∀ᶠ y in 𝓝 (D.anchors.point a), p.matchesAt y := by
  obtain ⟨r, hr, coincides⟩ := h.room
  filter_upwards [coincides, D.anchors.ordinary_converges.eventually (ball_mem_nhds _ hr)]
    with a ha hc
  exact ha (D.anchors.point a) hc rfl

theorem values (h : p.SameStage sub) (f : PacketFormula (E.d + 1) E.n E.m E.k) :
    ∀ᶠ a in atTop, ∀ᶠ y in 𝓝 (D.anchors.point a),
      D.history.value (p.raise f) y = E.history.value f (p.project y) :=
  h.germs.mono fun _ ha => p.formula_germ ha f

private theorem projected_dist (p : Retention E D) (t : Space D.n) :
    dist (t ∘ p.ordinary) E.b ≤ dist t D.b := by
  simp only [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (t - D.b))).2
  intro i
  simp only [Pi.sub_apply, Function.comp_apply, ← p.base i]
  exact norm_le_pi_norm (t - D.b) (p.ordinary i)

private theorem projected_sample (p : Retention E D) (t : Space D.n)
    (x : Space (D.n + D.k)) :
    p.project (Fin.append t (packetFreeInput x)) =
      Fin.append (t ∘ p.ordinary) (packetFreeInput (p.project x)) := by
  funext i
  induction i using Fin.addCases <;> simp [project, packetFreeInput]

/-- On the fixed ordinary ball the retested formula agrees with
the retained old formula at the selected free observations. -/
theorem matched_ordinary_samples (h : p.SameStage sub) (f : PacketFormula (E.d + 1) E.n E.m E.k) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ t ∈ ball D.b r,
      D.history.value (p.raise f) (Fin.append t (packetFreeInput (D.anchors.point a))) =
      E.history.value f (Fin.append (t ∘ p.ordinary) (packetFreeInput (E.anchors.point (sub a)))) := by
  obtain ⟨r, hr, room⟩ := h.room
  refine ⟨r, hr, ?_⟩
  filter_upwards [room,h.2.1] with a onRoom hit t ht
  let x := Fin.append t (packetFreeInput (D.anchors.point a))
  have ord : D.field.ordinaryInput x = t := by
    funext j
    simp [RealPacketField.ordinaryInput,x]
  have free : D.field.freeInput x = D.field.freeInput (D.anchors.point a) := by
    funext j
    simp [RealPacketField.freeInput,packetFreeInput,x]
  have eq := (p.formula_germ (onRoom x (ord.symm ▸ mem_ball.mp ht) free) f).self_of_nhds
  change D.history.value (p.raise f) x = _
  rw [eq,Function.comp_apply]
  unfold x
  rw [projected_sample,hit]

/-- Uniform ordinary limits of the two retested evaluations
have the same ordinary germ under the retained embedding. -/
theorem matched_ordinary_limits (h : p.SameStage sub) (f : PacketFormula (E.d + 1) E.n E.m E.k)
    {L : Space E.n → ℝ} {M : Space D.n → ℝ}
    {r₁ r₂ : ℝ} (pos₁ : 0 < r₁) (pos₂ : 0 < r₂)
    (old : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ t ∈ ball E.b r₁,
      |E.history.value f (Fin.append t (packetFreeInput (E.anchors.point a))) - L t| < ε)
    (new : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ t ∈ ball D.b r₂,
      |D.history.value (p.raise f) (Fin.append t (packetFreeInput (D.anchors.point a))) - M t| < ε) :
    M =ᶠ[𝓝 D.b] fun t => L (t ∘ p.ordinary) := by
  obtain ⟨r,hr,compared⟩ := h.matched_ordinary_samples f
  filter_upwards [ball_mem_nhds D.b (lt_min hr (lt_min pos₁ pos₂))] with t ht
  have near := lt_min_iff.mp (mem_ball.mp ht)
  obtain ⟨oldNear,newNear⟩ := lt_min_iff.mp near.2
  let oldSamples (a : ℕ) := E.history.value f (Fin.append (t ∘ p.ordinary) (packetFreeInput (E.anchors.point a)))
  let newSamples (a : ℕ) := D.history.value (p.raise f) (Fin.append t (packetFreeInput (D.anchors.point a)))
  have oldLim : Tendsto oldSamples atTop (𝓝 (L (t ∘ p.ordinary))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [old ε hε] with a ha
    simpa only [Real.dist_eq,oldSamples] using ha _ (mem_ball.mpr ((projected_dist p t).trans_lt oldNear))
  have newLim : Tendsto newSamples atTop (𝓝 (M t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [new ε hε] with a ha
    simpa only [Real.dist_eq,newSamples] using ha _ (mem_ball.mpr newNear)
  have samples : newSamples =ᶠ[atTop] oldSamples ∘ sub :=
    compared.mono fun _ eq => eq _ (mem_ball.mpr near.1)
  exact tendsto_nhds_unique newLim ((oldLim.comp h.1.tendsto_atTop).congr' samples.symm)

/-- Pull a bound back on the intersection of two ordinary balls,
retaining the selected free anchors exactly.
Source: `04-calculus.tex:561–568,1107–1137`. -/
theorem bound (h : p.SameStage sub) (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (old : PacketFormula.BoundedNear E.anchors.point E.b (E.history.value f)) :
    PacketFormula.BoundedNear D.anchors.point D.b (D.history.value (p.raise f)) := by
  obtain ⟨r, hr, onRoom⟩ := h.room
  obtain ⟨s, M, hs, hM, ready⟩ := old
  refine ⟨min r s, M, lt_min hr hs, hM, ?_⟩
  filter_upwards [onRoom, h.2.1, h.1.tendsto_atTop.eventually ready] with a ha hit hbound t ht
  let x := Fin.append t (packetFreeInput (D.anchors.point a))
  have ord : D.field.ordinaryInput x = t := by
    funext j
    simp [RealPacketField.ordinaryInput, x]
  have free : D.field.freeInput x = D.field.freeInput (D.anchors.point a) := by
    funext j
    simp [RealPacketField.freeInput, packetFreeInput, x]
  have eq := (p.formula_germ (ha x (ord.symm ▸ (lt_min_iff.mp (mem_ball.mp ht)).1) free) f).self_of_nhds
  change |D.history.value (p.raise f) x| ≤ M
  rw [eq, Function.comp_apply]
  unfold x
  rw [projected_sample, hit]
  exact hbound _ (lt_of_le_of_lt (projected_dist p t) (lt_min_iff.mp (mem_ball.mp ht)).2)

/-- The domain and limiting tuple of every analytic operation are
preserved, also inside an independent derivative or quotient.
Source: `04-calculus.tex:206–209,623–652,1121–1137`. -/
theorem admissible (h : p.SameStage sub) (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (old : Stage.wellFormed E.slots E.anchors f) :
    Stage.wellFormed D.slots D.anchors (p.raise f) := by
  induction f with
  | base _ | ordinary _ | const _ | monomial _ => exact trivial
  | add f g hf hg | mul f g hf hg => exact ⟨hf old.1, hg old.2⟩
  | deriv _ _ ih | freeDeriv _ _ ih => exact ih old
  | analytic s G U fs ih =>
    unfold Stage.wellFormed at old
    rw [PacketFormula.Admissible] at old
    obtain ⟨op, hol, real, inputs, bounds, z, hz, lim⟩ := old
    refine ⟨op, hol, real, fun i => ih i (inputs i),
      fun i => h.bound (fs i) (bounds i), z, hz, ?_⟩
    apply (lim.comp h.1.tendsto_atTop).congr'
    filter_upwards [h.germs, h.2.1] with a ha hit
    funext i
    have eq := (p.formula_germ ha (fs i)).self_of_nhds
    rw [Function.comp_apply, hit] at eq
    exact congrArg Complex.ofReal eq.symm

#print axioms values
#print axioms matched_ordinary_samples
#print axioms matched_ordinary_limits
#print axioms bound
#print axioms admissible

end SameStage
end Hilbert16.CleanRoom.Retention
