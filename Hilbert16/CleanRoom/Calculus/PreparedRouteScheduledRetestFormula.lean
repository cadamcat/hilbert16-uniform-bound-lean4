import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
/-! # Formula germs and bounds on the selected prepared retest -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.FlagSequences Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

open private selector_fderiv from Hilbert16.CleanRoom.RetainedCoordinates

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)

def position (i : Fin (E.n + E.k)) : Fin (D.n + D.k) :=
  Fin.addCases (fun j => Fin.castAdd D.k (p.ordinary j))
    (fun j => Fin.natAdd D.n (p.free j)) i

theorem position_injective : Function.Injective p.position := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [position, Fin.addCases_left, Fin.addCases_right]
  · intro h
    exact congrArg (Fin.castAdd E.k) (p.ordinary.injective (Fin.castAdd_inj.mp h))
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · intro h
    exact congrArg (Fin.natAdd E.n) (p.free.injective (Fin.natAdd_injective _ _ h))

theorem project_eq : p.project (𝕜 := ℝ) = ⇑(coordinateSelector p.position) := by
  funext x i
  induction i using Fin.addCases <;>
    simp [project, position]

/-- Differentiate before making the substitution. Source:
`04-calculus.tex:95–109,356–402,1121–1133`. -/
theorem derivative {f : Space (D.n + D.k) → ℝ} {g : Space (E.n + E.k) → ℝ}
    {x : Space (D.n + D.k)} (h : f =ᶠ[𝓝 x] g ∘ p.project) (i : Fin (E.n + E.k)) :
    fderiv ℝ f x (Pi.single (p.position i) 1) =
      fderiv ℝ g (p.project x) (Pi.single i 1) := by
  rw [h.fderiv_eq, p.project_eq]
  exact selector_fderiv p.position_injective g x i

/-- A fixed formula agrees on an open room of the independent
variables, including derivatives in both blocks of inputs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:256–281`. -/
theorem formula_germ {x : Space (D.n + D.k)} (h : ∀ᶠ z in 𝓝 x, p.AtPoint z)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) :
    PacketFormula.value D.slots (p.raise f) =ᶠ[𝓝 x] (PacketFormula.value E.slots f ∘ p.project) := by
  induction f with
  | base i => exact h.mono fun _ hz => hz.value i
  | ordinary j =>
    filter_upwards with z
    simp [PacketFormula.value, raise, PacketFormula.map, PacketFormula.eval, project]
  | const _ => exact EventuallyEq.rfl
  | monomial γ =>
    filter_upwards [h] with z hz
    simp only [PacketFormula.value, raise, PacketFormula.map, PacketFormula.eval,
      Function.comp_apply, extendScaleCoefficient_sum]
    exact congrArg (fun r : ℝ => Real.exp (-r))
      (Finset.sum_congr rfl fun i _ => congrArg (γ i * ·) (hz.scale i))
  | add _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with z ha hb
    exact congrArg₂ (· + ·) ha hb
  | mul _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with z ha hb
    exact congrArg₂ (· * ·) ha hb
  | deriv i _ ih =>
    filter_upwards [ih.eventually_nhds] with z hz
    have der := p.derivative hz (Fin.castAdd E.k i)
    rw [position, Fin.addCases_left] at der
    exact der
  | freeDeriv i _ ih =>
    filter_upwards [ih.eventually_nhds] with z hz
    have der := p.derivative hz (Fin.natAdd E.n i)
    rw [position, Fin.addCases_right] at der
    exact der
  | analytic s G U fs ih =>
    filter_upwards [eventually_all.mpr ih] with z hz
    exact congrArg (fun v : ComplexSpace s => (G v).re)
      (funext fun i => congrArg Complex.ofReal (hz i))


variable {p} {sub : ℕ → ℕ}

namespace SameStage

variable {compare : Fin (E.d + 1) → Prop}

/-- At every old free anchor in the retained tail, there is a fixed
ordinary ball of coincidence. The free radii may depend on the anchor.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:256–269`. -/
theorem room (h : p.SameStage sub compare) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x : Space (D.n + D.k),
      dist (D.field.ordinaryInput x) D.b < r →
      D.field.freeInput x = D.field.freeInput (D.anchors.point a) →
      ∀ᶠ y in 𝓝 x, p.AtPoint y := by
  obtain ⟨r, hr, ready⟩ := h.common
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
  exact hroom y h1 (hw ▸ (mem_ball.mp h2))

theorem germs (h : p.SameStage sub compare) :
    ∀ᶠ a in atTop, ∀ᶠ y in 𝓝 (D.anchors.point a), p.AtPoint y := by
  obtain ⟨r, hr, coincides⟩ := h.room
  filter_upwards [coincides, D.anchors.ordinary_converges.eventually (ball_mem_nhds _ hr)]
    with a ha hc
  exact ha (D.anchors.point a) hc rfl

theorem values (h : p.SameStage sub compare) (f : PacketFormula (E.d + 1) E.n E.m E.k) :
    ∀ᶠ a in atTop, ∀ᶠ y in 𝓝 (D.anchors.point a),
      PacketFormula.value D.slots (p.raise f) y = PacketFormula.value E.slots f (p.project y) :=
  h.germs.mono fun _ ha => p.formula_germ ha f

private theorem projected_dist (p : ScheduledPreparedRetention E D) (t : Space D.n) :
    dist (t ∘ p.ordinary) E.b ≤ dist t D.b := by
  simp only [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (t - D.b))).2
  intro i
  simp only [Pi.sub_apply, Function.comp_apply, ← p.base i]
  exact norm_le_pi_norm (t - D.b) (p.ordinary i)

private theorem projected_sample (p : ScheduledPreparedRetention E D) (t : Space D.n)
    (x : Space (D.n + D.k)) :
    p.project (Fin.append t (packetFreeInput x)) =
      Fin.append (t ∘ p.ordinary) (packetFreeInput (p.project x)) := by
  funext i
  induction i using Fin.addCases <;> simp [project, packetFreeInput]

/-- On the fixed ordinary ball the retested formula agrees with
the retained old formula at the selected free observations. -/
theorem matched_ordinary_samples (h : p.SameStage sub compare) (f : PacketFormula (E.d + 1) E.n E.m E.k) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ t ∈ ball D.b r,
      PacketFormula.value D.slots (p.raise f) (Fin.append t (packetFreeInput (D.anchors.point a))) =
      PacketFormula.value E.slots f (Fin.append (t ∘ p.ordinary) (packetFreeInput (E.anchors.point (sub a)))) := by
  obtain ⟨r, hr, room⟩ := h.room
  refine ⟨r, hr, ?_⟩
  filter_upwards [room,h.anchors] with a onRoom hit t ht
  let x := Fin.append t (packetFreeInput (D.anchors.point a))
  have ord : D.field.ordinaryInput x = t := by
    funext j
    simp [RealPacketField.ordinaryInput,x]
  have free : D.field.freeInput x = D.field.freeInput (D.anchors.point a) := by
    funext j
    simp [RealPacketField.freeInput,packetFreeInput,x]
  have eq := (p.formula_germ (onRoom x (ord.symm ▸ mem_ball.mp ht) free) f).self_of_nhds
  change PacketFormula.value D.slots (p.raise f) x = _
  rw [eq,Function.comp_apply]
  unfold x
  rw [projected_sample,hit]

/-- Uniform ordinary limits of the two retested evaluations
have the same ordinary germ under the retained embedding. -/
theorem matched_ordinary_limits (h : p.SameStage sub compare) (f : PacketFormula (E.d + 1) E.n E.m E.k)
    {L : Space E.n → ℝ} {M : Space D.n → ℝ}
    {r₁ r₂ : ℝ} (pos₁ : 0 < r₁) (pos₂ : 0 < r₂)
    (old : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ t ∈ ball E.b r₁,
      |PacketFormula.value E.slots f (Fin.append t (packetFreeInput (E.anchors.point a))) - L t| < ε)
    (new : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in atTop, ∀ t ∈ ball D.b r₂,
      |PacketFormula.value D.slots (p.raise f) (Fin.append t (packetFreeInput (D.anchors.point a))) - M t| < ε) :
    M =ᶠ[𝓝 D.b] fun t => L (t ∘ p.ordinary) := by
  obtain ⟨r,hr,compared⟩ := h.matched_ordinary_samples f
  filter_upwards [ball_mem_nhds D.b (lt_min hr (lt_min pos₁ pos₂))] with t ht
  have near := lt_min_iff.mp (mem_ball.mp ht)
  obtain ⟨oldNear,newNear⟩ := lt_min_iff.mp near.2
  let oldSamples (a : ℕ) := PacketFormula.value E.slots f (Fin.append (t ∘ p.ordinary) (packetFreeInput (E.anchors.point a)))
  let newSamples (a : ℕ) := PacketFormula.value D.slots (p.raise f) (Fin.append t (packetFreeInput (D.anchors.point a)))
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
  exact tendsto_nhds_unique newLim ((oldLim.comp h.strict.tendsto_atTop).congr' samples.symm)

/-- Pull a bound back on the intersection of two ordinary balls,
retaining the selected free anchors exactly.
Source: `04-calculus.tex:561–568,1107–1137`. -/
theorem bound (h : p.SameStage sub compare) (f : PacketFormula (E.d + 1) E.n E.m E.k)
    (old : PacketFormula.BoundedNear E.anchors.point E.b (PacketFormula.value E.slots f)) :
    PacketFormula.BoundedNear D.anchors.point D.b (PacketFormula.value D.slots (p.raise f)) := by
  obtain ⟨r, hr, onRoom⟩ := h.room
  obtain ⟨s, M, hs, hM, ready⟩ := old
  refine ⟨min r s, M, lt_min hr hs, hM, ?_⟩
  filter_upwards [onRoom, h.anchors, h.strict.tendsto_atTop.eventually ready] with a ha hit hbound t ht
  let x := Fin.append t (packetFreeInput (D.anchors.point a))
  have ord : D.field.ordinaryInput x = t := by
    funext j
    simp [RealPacketField.ordinaryInput, x]
  have free : D.field.freeInput x = D.field.freeInput (D.anchors.point a) := by
    funext j
    simp [RealPacketField.freeInput, packetFreeInput, x]
  have eq := (p.formula_germ (ha x (ord.symm ▸ (lt_min_iff.mp (mem_ball.mp ht)).1) free) f).self_of_nhds
  change |PacketFormula.value D.slots (p.raise f) x| ≤ M
  rw [eq, Function.comp_apply]
  unfold x
  rw [projected_sample, hit]
  exact hbound _ (lt_of_le_of_lt (projected_dist p t) (lt_min_iff.mp (mem_ball.mp ht)).2)

/-- The domain and limiting tuple of every analytic operation are
preserved, also inside an independent derivative or quotient.
Source: `04-calculus.tex:206–209,623–652,1121–1137`. -/
theorem admissible (h : p.SameStage sub compare) (f : PacketFormula (E.d + 1) E.n E.m E.k)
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
    apply (lim.comp h.strict.tendsto_atTop).congr'
    filter_upwards [h.germs, h.anchors] with a ha hit
    funext i
    have eq := (p.formula_germ ha (fs i)).self_of_nhds
    rw [Function.comp_apply, hit] at eq
    exact congrArg Complex.ofReal eq.symm

end SameStage

#print axioms formula_germ
#print axioms SameStage.matched_ordinary_limits
#print axioms SameStage.bound
#print axioms SameStage.admissible

end Hilbert16.CleanRoom.ScheduledPreparedRetention
