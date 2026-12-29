import Hilbert16.CleanRoom.Calculus.PositiveNegativeLast
/-! # The rate of the deleted children fixed before the configurations

The decay of the deleted children of a zero prefix has its rate from the zero subtree: the upgrade of the zero subtree
fixes a constant `c₀ > 0` before the controlled family, from the request, the flag constants and the growth and
precision constants of the packet, and only the factor in front depends on the family. In this form
(`NegativeRateBelowLast`) the rate `c₀` and an angle `θ₀` are fixed after the words and before the configurations, and
along the points of ONE configuration with angles below `θ₀`, before the last band, a subsequence of the deleted
children decays as `K exp (-c₀ V_j)` with its own `K` (`CoreConfiguration.ChildDecayAt`).

Then the ceiling of the angles is explicit: below `c₀ / (4 (κ + 1))`, `κ` the largest normalizing exponent
`budget + 2 - a` of the words, the decay at the rate `c₀` is below the normalized size `exp (-(budget + 2 - a) Re Z_j)`
once `V_j` passes the logarithm of `K`, and each configuration finds its level by itself
(`CoreConfiguration.exists_level_of_decayAt`); no contradiction over configurations is needed and no constant is shared
between the families (`negativeCoreAsked_of_rate`). At the last band the deleted children vanish as before.
Source: `03-separation.tex:200–204,1081–1090,1211–1218`; `04-calculus.tex:494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- Along a sequence of selected points before the last band, ready at the levels `q` and with join costs at
least `q`, a subsequence of the deleted children has jets along the subwords of the word at most
`K exp (-c₀ V_j)`, with `K` chosen for the sequence. -/
def CoreConfiguration.ChildDecayAtOn (c : CoreConfiguration D continuation room words) (c₀ : ℝ)
    (selected : c.Point → Prop) : Prop :=
  ∀ p : ℕ → c.Point, (∀ q, (p q).t.band.val + 1 < m) → (∀ q, selected (p q)) →
    (∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
    (∀ q : ℕ, (q : ℝ) ≤ c.joinAt (p q)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ᶠ q in atTop, ∀ a ∈ ((D.plan c.Q).truncation (p (ψ q)).t (p (ψ q)).ht).terms, a < 0 →
        ∀ u : List (ComplexDerivativeSlot (n + k)), u.Sublist (p (ψ q)).word →
          ‖((c.O.evaluation (p (ψ q)).i).raw (p (ψ q)).t.sign
            (PacketLabel.child (p (ψ q)).t.band (p (ψ q)).t.prefixValues a)).jet u (p (ψ q)).z‖ ≤
            K * Real.exp (-c₀ * c.joinAt (p (ψ q)))

/-- The selected-point normalization uses the real scale at those points.
Its upper bound may come from the point's cosine cap instead of the
whole contour. Source: `04-calculus.tex:301–309,494–537`. -/
theorem CoreConfiguration.exists_level_of_decayAt_on_with_scale (c : CoreConfiguration D continuation room words)
    (positive : C.tree.array.IsPositive) {T : Set (ComplexSpace n)}
    (fitsT : ∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 → a ∈ C.tree.children sign j π → a < 0 →
      ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
        T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain)
    (inT : (D.plan c.Q).working.ordinary.larger ⊆ T) {c₀ θ κmax : ℝ} (hc₀ : 0 < c₀)
    (hκ : ∀ p : c.Point, ∀ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms, a < 0 → p.t.budget + 2 - a ≤ κmax)
    (hθ : θ ≤ c₀ / (4 * (max κmax 0 + 1)))
    {selected : c.Point → Prop}
    (scale : ∀ p : ℕ → c.Point, (∀ q, selected (p q)) →
      (∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p q).i (p q).z) →
      ∀ᶠ q in atTop, 0 ≤ θ ∧ c.scaleAt (p q) ≤ 2 * θ * c.joinAt (p q))
    (decay : c.ChildDecayAtOn c₀ selected) :
    ∃ q₀ : ℕ, ∀ p : c.Point, selected p → ForwardTarget c.A (rateGapLevelThreshold m (q₀ : ℝ)) p.i p.z →
      c.Bound 1 p := by
  by_contra h
  push_neg at h
  choose p select target bad using h
  obtain ⟨l₀, hl₀⟩ := c.exists_level_bound
  obtain ⟨l₂, hl₂⟩ := c.exists_level_join
  obtain ⟨l₃, hl₃⟩ := c.exists_level_last positive fitsT
  obtain ⟨N, h0, h2, h3⟩ : ∃ N : ℕ, l₀ ≤ N ∧ l₂ ≤ N ∧ l₃ ≤ N :=
    ⟨max l₀ (max l₂ l₃), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨p', hp'⟩ : ∃ p' : ℕ → c.Point, ∀ q, p' q = p (q + N) := ⟨fun q => p (q + N), fun _ => rfl⟩
  have target' : ∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (((q + N : ℕ)) : ℝ))
      (p' q).i (p' q).z := by
    intro q
    rw [hp']
    exact target (q + N)
  have bad' : ∀ q : ℕ, ¬ c.Bound 1 (p' q) := by
    intro q
    rw [hp']
    exact bad (q + N)
  have nonlast : ∀ q, (p' q).t.band.val + 1 < m := by
    intro q
    by_contra hl
    have last : (p' q).t.band.val + 1 = m := by have := (p' q).t.band.isLt; omega
    exact bad' q ((hl₃ (q + N) (h3.trans (Nat.le_add_left N q)) (p' q) (target' q) last inT).trans
      (mul_le_mul_of_nonneg_right zero_le_one (Real.exp_pos _).le))
  have targets : ∀ q : ℕ, ForwardTarget c.A (rateGapLevelThreshold m (q : ℝ)) (p' q).i (p' q).z :=
    fun q => (target' q).level_mono (by exact_mod_cast Nat.le_add_right q N)
  have joins : ∀ q : ℕ, (q : ℝ) ≤ c.joinAt (p' q) := fun q =>
    le_trans (by exact_mod_cast Nat.le_add_right q N) (hl₂ (q + N) (h2.trans (Nat.le_add_left N q)) (p' q) (target' q))
  have selected' (q : ℕ) : selected (p' q) := by
    rw [hp']
    exact select (q + N)
  obtain ⟨ψ, hψ, K, hK, small⟩ := decay p' nonlast selected' targets joins
  have far : Tendsto (fun q => c.joinAt (p' (ψ q))) atTop atTop :=
    tendsto_atTop_mono (fun q => le_trans (by exact_mod_cast hψ.id_le q) (joins (ψ q))) tendsto_natCast_atTop_atTop
  have smallScale := scale (p' ∘ ψ) (fun q => selected' (ψ q))
    (fun q => (targets (ψ q)).level_mono (by exact_mod_cast hψ.id_le q))
  obtain ⟨q, hdec, ⟨angle, hscale⟩, hV⟩ :=
    (small.and (smallScale.and (far.eventually (eventually_ge_atTop (max 0 (2 * Real.log K / c₀)))))).exists
  apply bad' (ψ q)
  refine hl₀ (ψ q + N) (h0.trans (Nat.le_add_left N (ψ q))) (p' (ψ q)) (target' (ψ q)) ?_
  intro a ha hneg u hu
  refine (hdec a ha hneg u hu).trans ?_
  have hV0 : 0 ≤ c.joinAt (p' (ψ q)) := (le_max_left _ _).trans hV
  have hlog : 2 * Real.log K ≤ c₀ * c.joinAt (p' (ψ q)) := by
    have := (le_max_right _ _).trans hV
    rw [div_le_iff₀ hc₀] at this
    linarith
  have hz := (p' (ψ q)).hz
  have hS0 : 0 ≤ c.scaleAt (p' (ψ q)) :=
    (scale_re_pos_belowSide (c.O.family.test (p' (ψ q)).i).geometry hz.1 hz.2.2).le
  refine le_normalized_of_decay hK hS0 hscale angle hV0 ?_ hlog
  have hm : max ((p' (ψ q)).t.budget + 2 - a) 0 ≤ max κmax 0 + 1 := by
    have := max_le_max (hκ (p' (ψ q)) a ha hneg) (le_refl (0 : ℝ))
    linarith
  have hm0 : 0 ≤ max ((p' (ψ q)).t.budget + 2 - a) 0 := le_max_right _ _
  have hθ' : θ * (4 * (max κmax 0 + 1)) ≤ c₀ := by
    rwa [le_div_iff₀ (by positivity)] at hθ
  nlinarith [mul_le_mul_of_nonneg_right hm angle]

/-- A configuration whose deleted children decay at the rate `c₀`, with angles below `c₀ / (4 (κ + 1))`, `κ` above the
normalizing exponents of its deleted children, has a level from which the deleted children are bounded with the
constant `1` at its points: by contradiction along one sequence of its points, which lie before the last band past the
level of the last band, read by the decay; past `2 log K / c₀` the decay is below the normalized size.
Source: `04-calculus.tex:301–309,494–537`. -/
theorem CoreConfiguration.exists_level_of_decayAt_on (c : CoreConfiguration D continuation room words)
    (positive : C.tree.array.IsPositive) {T : Set (ComplexSpace n)}
    (fitsT : ∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 → a ∈ C.tree.children sign j π → a < 0 →
      ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
        T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain)
    (inT : (D.plan c.Q).working.ordinary.larger ⊆ T) {c₀ θ κmax : ℝ} (hc₀ : 0 < c₀)
    (hκ : ∀ p : c.Point, ∀ a ∈ ((D.plan c.Q).truncation p.t p.ht).terms, a < 0 → p.t.budget + 2 - a ≤ κmax)
    (angles : c.AnglesBelow θ) (hθ : θ ≤ c₀ / (4 * (max κmax 0 + 1)))
    {selected : c.Point → Prop} (decay : c.ChildDecayAtOn c₀ selected) :
    ∃ q₀ : ℕ, ∀ p : c.Point, selected p → ForwardTarget c.A (rateGapLevelThreshold m (q₀ : ℝ)) p.i p.z →
      c.Bound 1 p := by
  refine c.exists_level_of_decayAt_on_with_scale positive fitsT inT hc₀ hκ hθ ?_ decay
  intro p _ targets
  obtain ⟨q₀, scale⟩ := c.exists_level_scale
  filter_upwards [eventually_ge_atTop q₀] with q late
  have angle := c.epsilon_le_of_anglesBelow angles (p q).i (p q).t.band
  have angle0 := ((c.O.family.test (p q).i).geometry.epsilon_positive (p q).t.band).le
  have join0 : 0 ≤ c.joinAt (p q) :=
    div_nonneg (Real.exp_pos _).le
      (((c.O.family.test (p q).i).geometry.rates_positive (p q).t.sign (p q).t.band (p q).z.re (p q).hz.1.1).le)
  change c.epsAt (p q) ≤ θ at angle
  exact ⟨angle0.trans angle, (scale q late (p q) (targets q)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left angle (by norm_num)) join0)⟩

end Hilbert16.CleanRoom
