import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Flows.LocalAnalyticFlow
/-!
# Analytic dependence of solutions along a compact trajectory

For a real-analytic time-dependent field `f (p, t, x)` on an open domain and a solution `z` on
`[0, 1]` at the parameter `p₀`, the solutions with nearby parameters and initial states exist on
a slightly larger open time interval and depend analytically on parameter, initial state and
time. The proof composes finitely many local analytic flows along the trajectory; neighbouring
pieces agree by uniqueness of solutions.
-/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace Hilbert16.Flows

universe uP uX

variable {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A local analytic flow with variable initial time: `Ψ (((p, τ), x), s)` is the state at time
`τ + s` of the solution with parameter `p` passing through `x` at time `τ`. -/
def IsTimeChart (D : Set (P × ℝ × X)) (f : P × ℝ × X → X) (ρ : ℝ) (w₀ : (P × ℝ) × X)
    (Ψ : ((P × ℝ) × X) × ℝ → X) : Prop :=
  0 < ρ ∧ AnalyticOnNhd ℝ Ψ (ball w₀ ρ ×ˢ Ioo (-ρ) ρ) ∧
    (∀ w ∈ ball w₀ ρ, Ψ (w, 0) = w.2) ∧
    ∀ w ∈ ball w₀ ρ, ∀ s ∈ Ioo (-ρ) ρ,
      (w.1.1, w.1.2 + s, Ψ (w, s)) ∈ D ∧
      HasDerivAt (fun u => Ψ (w, u)) (f (w.1.1, w.1.2 + s, Ψ (w, s))) s

/-- Every point of the domain is the centre of a local analytic flow with variable initial
time. -/
theorem exists_timeChart {D : Set (P × ℝ × X)} {f : P × ℝ × X → X}
    (hD : IsOpen D) (hf : AnalyticOnNhd ℝ f D) {q : P × ℝ × X} (hq : q ∈ D) :
    ∃ ρ : ℝ, ∃ Ψ : ((P × ℝ) × X) × ℝ → X, IsTimeChart D f ρ ((q.1, q.2.1), q.2.2) Ψ := by
  let m : (P × ℝ) × ℝ × X → P × ℝ × X := fun r => (r.1.1, r.1.2 + r.2.1, r.2.2)
  have hm : Continuous m := by fun_prop
  have hma : ∀ r, AnalyticAt ℝ m r := fun r =>
    (analyticAt_fst.comp analyticAt_fst).prod
      (((analyticAt_snd.comp analyticAt_fst).add (analyticAt_fst.comp analyticAt_snd)).prod
        (analyticAt_snd.comp analyticAt_snd))
  have hS : IsOpen (m ⁻¹' D) := hD.preimage hm
  have hfm : AnalyticOnNhd ℝ (f ∘ m) (m ⁻¹' D) := fun r hr => (hf _ hr).comp (hma r)
  have hq' : (((q.1, q.2.1), (0 : ℝ), q.2.2) : (P × ℝ) × ℝ × X) ∈ m ⁻¹' D := by
    simpa [m] using hq
  obtain ⟨ρ, hρ, Ψ, hΨa, hΨ0, hΨode⟩ := exists_local_analytic_flow hS hfm hq'
  refine ⟨ρ, Ψ, hρ, hΨa, hΨ0, ?_⟩
  intro w hw s hs
  obtain ⟨hmem, hder⟩ := hΨode w hw s hs
  simp only [m, Function.comp_def, zero_add] at hmem hder
  exact ⟨hmem, hder⟩

/-- Analytic solution family on the time interval `(-η, T + η)` agreeing with the reference
trajectory on `[0, T]`. -/
def FlowClaim (D : Set (P × ℝ × X)) (f : P × ℝ × X → X) (p₀ : P) (z : ℝ → X) (T : ℝ) :
    Prop :=
  ∃ (U : Set (P × X)) (η : ℝ) (Φ : (P × X) × ℝ → X),
    IsOpen U ∧ (p₀, z 0) ∈ U ∧ 0 < η ∧
    AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-η) (T + η)) ∧
    (∀ w ∈ U, Φ (w, 0) = w.2) ∧
    (∀ w ∈ U, ∀ t ∈ Ioo (-η) (T + η),
      (w.1, t, Φ (w, t)) ∈ D ∧ HasDerivAt (fun s => Φ (w, s)) (f (w.1, t, Φ (w, t))) t) ∧
    ∀ t ∈ Icc 0 T, Φ ((p₀, z 0), t) = z t

/-- A local flow centred at the initial point starts the solution family. -/
theorem flowClaim_zero {D : Set (P × ℝ × X)} {f : P × ℝ × X → X} {p₀ : P} {z : ℝ → X}
    {ρ : ℝ} {Ψ : ((P × ℝ) × X) × ℝ → X} (hchart : IsTimeChart D f ρ ((p₀, 0), z 0) Ψ) :
    FlowClaim D f p₀ z 0 := by
  obtain ⟨hρ, hΨa, hΨ0, hΨode⟩ := hchart
  let ι : P × X → (P × ℝ) × X := fun w => ((w.1, 0), w.2)
  have hι : Continuous ι := by fun_prop
  have hιa : ∀ w, AnalyticAt ℝ ι w := fun w =>
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  let U : Set (P × X) := ι ⁻¹' ball ((p₀, 0), z 0) ρ
  refine ⟨U, ρ, fun wt => Ψ (ι wt.1, wt.2), isOpen_ball.preimage hι, ?_, hρ, ?_, ?_, ?_, ?_⟩
  · change ι (p₀, z 0) ∈ ball ((p₀, 0), z 0) ρ
    exact mem_ball_self hρ
  · rintro ⟨w, t⟩ ⟨hw, ht⟩
    have ht' : t ∈ Ioo (-ρ) ρ := ⟨ht.1, by simpa using ht.2⟩
    exact (hΨa (ι w, t) ⟨hw, ht'⟩).comp_of_eq
      (((hιa w).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl
  · intro w hw
    exact hΨ0 (ι w) hw
  · intro w hw t ht
    have ht' : t ∈ Ioo (-ρ) ρ := ⟨ht.1, by simpa using ht.2⟩
    obtain ⟨hmem, hder⟩ := hΨode (ι w) hw t ht'
    simp only [ι, zero_add] at hmem hder
    exact ⟨hmem, hder⟩
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact hΨ0 (ι (p₀, z 0)) (mem_ball_self hρ)

/-- Extension of the solution family by one local analytic flow. -/
theorem flowClaim_step {D : Set (P × ℝ × X)} {f : P × ℝ × X → X}
    (hf : AnalyticOnNhd ℝ f D) {p₀ : P} {z : ℝ → X}
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, z t) ∈ D)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (f (p₀, t, z t)) t)
    {T' T : ℝ} (hT' : 0 ≤ T') (hT'T : T' ≤ T) (hT1 : T ≤ 1)
    (hclaim : FlowClaim D f p₀ z T')
    {ρ : ℝ} {w₀ : (P × ℝ) × X} {Ψ : ((P × ℝ) × X) × ℝ → X}
    (hchart : IsTimeChart D f ρ w₀ Ψ) (hbase : ((p₀, T'), z T') ∈ ball w₀ ρ)
    (hlen : T - T' < ρ) : FlowClaim D f p₀ z T := by
  obtain ⟨U, η, Φ, hU, hU0, hη, hΦa, hΦ0, hΦode, hΦz⟩ := hclaim
  obtain ⟨hρ, hΨa, hΨ0, hΨode⟩ := hchart
  let χ : P × X → (P × ℝ) × X := fun w => ((w.1, T'), Φ (w, T'))
  have hT'mem : T' ∈ Ioo (-η) (T' + η) := ⟨by linarith, by linarith⟩
  have hχa : ∀ w ∈ U, AnalyticAt ℝ χ w := fun w hw =>
    (analyticAt_fst.prod analyticAt_const).prod
      ((hΦa (w, T') ⟨hw, hT'mem⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  let U' : Set (P × X) := U ∩ χ ⁻¹' ball w₀ ρ
  have hU' : IsOpen U' :=
    ContinuousOn.isOpen_inter_preimage (fun w hw => (hχa w hw).continuousAt.continuousWithinAt)
      hU isOpen_ball
  have hχ0 : χ (p₀, z 0) = ((p₀, T'), z T') := by
    change ((p₀, T'), Φ ((p₀, z 0), T')) = ((p₀, T'), z T')
    rw [hΦz T' ⟨hT', le_rfl⟩]
  have hU'0 : (p₀, z 0) ∈ U' := by
    refine ⟨hU0, ?_⟩
    change χ (p₀, z 0) ∈ ball w₀ ρ
    rw [hχ0]
    exact hbase
  let Ψe : (P × X) × ℝ → X := fun wt => Ψ (χ wt.1, wt.2 - T')
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min η ρ := ⟨_, rfl⟩
  have hm : 0 < m := by rw [hmdef]; exact lt_min hη hρ
  have hmη : m ≤ η := by rw [hmdef]; exact min_le_left _ _
  have hmρ : m ≤ ρ := by rw [hmdef]; exact min_le_right _ _
  have hΨe : ∀ w ∈ U', ∀ t ∈ Ioo (T' - ρ) (T' + ρ),
      (w.1, t, Ψe (w, t)) ∈ D ∧
        HasDerivAt (fun s => Ψe (w, s)) (f (w.1, t, Ψe (w, t))) t := by
    intro w hw t ht
    have hs : t - T' ∈ Ioo (-ρ) ρ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hD', hd⟩ := hΨode (χ w) hw.2 (t - T') hs
    have hsum : (χ w).1.2 + (t - T') = t := by
      change T' + (t - T') = t
      ring
    rw [hsum] at hD' hd
    exact ⟨hD', hd.comp_sub_const t T'⟩
  have hseam : ∀ w ∈ U', ∀ t ∈ Ioo (T' - m) (T' + m), Φ (w, t) = Ψe (w, t) := by
    intro w hw t ht
    refine eqOn_Ioo_of_analytic (analyticOnNhd_slice hf w.1) (a := T' - m) (b := T' + m)
      (t₁ := T') (γ := fun s => Φ (w, s)) (δ := fun s => Ψe (w, s)) ?_ ?_
      ⟨by linarith, by linarith⟩ ?_ ht
    · intro s hs
      exact hΦode w hw.1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · intro s hs
      exact hΨe w hw s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · change Φ (w, T') = Ψ (χ w, T' - T')
      rw [sub_self, hΨ0 (χ w) hw.2]
  let Φ' : (P × X) × ℝ → X := fun wt => if wt.2 ≤ T' then Φ wt else Ψe wt
  have hR1 : ∀ w ∈ U', ∀ t ∈ Ioo (-η) (T' + m), Φ' (w, t) = Φ (w, t) := by
    intro w hw t ht
    by_cases h : t ≤ T'
    · simp [Φ', h]
    · simp only [Φ', h, if_false]
      exact (hseam w hw t ⟨by linarith, ht.2⟩).symm
  have hR2 : ∀ w ∈ U', ∀ t ∈ Ioo (T' - m) (T' + ρ), Φ' (w, t) = Ψe (w, t) := by
    intro w hw t ht
    by_cases h : t ≤ T'
    · simp only [Φ', h, if_true]
      exact hseam w hw t ⟨ht.1, by linarith⟩
    · simp [Φ', h]
  have hEv1 : ∀ w ∈ U', ∀ t ∈ Ioo (-η) (T' + m), Φ' =ᶠ[𝓝 (w, t)] Φ := by
    intro w hw t ht
    filter_upwards [(hU'.prod isOpen_Ioo).mem_nhds (show (w, t) ∈ U' ×ˢ Ioo (-η) (T' + m)
      from ⟨hw, ht⟩)] with q hq
    exact hR1 q.1 hq.1 q.2 hq.2
  have hEv2 : ∀ w ∈ U', ∀ t ∈ Ioo (T' - m) (T' + ρ), Φ' =ᶠ[𝓝 (w, t)] Ψe := by
    intro w hw t ht
    filter_upwards [(hU'.prod isOpen_Ioo).mem_nhds (show (w, t) ∈ U' ×ˢ Ioo (T' - m) (T' + ρ)
      from ⟨hw, ht⟩)] with q hq
    exact hR2 q.1 hq.1 q.2 hq.2
  have hΨea : ∀ w ∈ U', ∀ t ∈ Ioo (T' - m) (T' + ρ), AnalyticAt ℝ Ψe (w, t) := by
    intro w hw t ht
    have hs : t - T' ∈ Ioo (-ρ) ρ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hΨa (χ w, t - T') ⟨hw.2, hs⟩).comp_of_eq
      (((hχa w hw.1).comp_of_eq analyticAt_fst rfl).prod
        (analyticAt_snd.sub analyticAt_const)) rfl
  obtain ⟨η', hη'def⟩ : ∃ η' : ℝ, η' = min η (T' + ρ - T) := ⟨_, rfl⟩
  have hη' : 0 < η' := by rw [hη'def]; exact lt_min hη (by linarith)
  have hη'η : η' ≤ η := by rw [hη'def]; exact min_le_left _ _
  have hη'ρ : η' ≤ T' + ρ - T := by rw [hη'def]; exact min_le_right _ _
  have hcover : ∀ t ∈ Ioo (-η') (T + η'),
      t ∈ Ioo (-η) (T' + m) ∨ t ∈ Ioo (T' - m) (T' + ρ) := by
    intro t ht
    by_cases h : t < T' + m
    · exact Or.inl ⟨by linarith [ht.1], h⟩
    · exact Or.inr ⟨by linarith, by linarith [ht.2]⟩
  refine ⟨U', η', Φ', hU', hU'0, hη', ?_, ?_, ?_, ?_⟩
  · rintro ⟨w, t⟩ ⟨hw, ht⟩
    rcases hcover t ht with h1 | h2
    · exact (hΦa (w, t) ⟨hw.1, ⟨h1.1, by linarith [h1.2]⟩⟩).congr (hEv1 w hw t h1).symm
    · exact (hΨea w hw t h2).congr (hEv2 w hw t h2).symm
  · intro w hw
    rw [hR1 w hw 0 ⟨by linarith, by linarith⟩]
    exact hΦ0 w hw.1
  · intro w hw t ht
    rcases hcover t ht with h1 | h2
    · have hev : (fun s => Φ' (w, s)) =ᶠ[𝓝 t] (fun s => Φ (w, s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds h1] with s hs
        exact hR1 w hw s hs
      obtain ⟨hmem, hder⟩ := hΦode w hw.1 t ⟨h1.1, by linarith [h1.2]⟩
      rw [hR1 w hw t h1]
      exact ⟨hmem, hder.congr_of_eventuallyEq hev⟩
    · have hev : (fun s => Φ' (w, s)) =ᶠ[𝓝 t] (fun s => Ψe (w, s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds h2] with s hs
        exact hR2 w hw s hs
      obtain ⟨hmem, hder⟩ := hΨe w hw t ⟨by linarith [h2.1], h2.2⟩
      rw [hR2 w hw t h2]
      exact ⟨hmem, hder.congr_of_eventuallyEq hev⟩
  · intro t ht
    by_cases h : t ≤ T'
    · rw [hR1 (p₀, z 0) hU'0 t ⟨by linarith [ht.1], by linarith⟩]
      exact hΦz t ⟨ht.1, h⟩
    · push_neg at h
      have hTlt : T < T' + ρ := by linarith
      rw [hR2 (p₀, z 0) hU'0 t ⟨by linarith, by linarith [ht.2]⟩]
      have hEq := eqOn_Icc_of_analytic_right (analyticOnNhd_slice hf p₀) (a := T') (b := T)
        (γ := fun s => Ψe ((p₀, z 0), s)) (δ := z)
        (fun s hs => (hΨe (p₀, z 0) hU'0 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
          |>.continuousAt.continuousWithinAt)
        (fun s hs => (hΨe (p₀, z 0) hU'0 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1)
        (fun s hs => (hΨe (p₀, z 0) hU'0 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
          |>.hasDerivWithinAt)
        (fun s hs => (hz s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          |>.continuousAt.continuousWithinAt)
        (fun s hs => (hz s ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivWithinAt)
        (by
          change Ψ (χ (p₀, z 0), T' - T') = z T'
          rw [sub_self, hΨ0 _ hU'0.2, hχ0])
      exact hEq ⟨h.le, ht.2⟩

/-- Analytic dependence of solutions on parameters and initial states along a compact
trajectory of a real-analytic time-dependent field. -/
theorem exists_analytic_flow_along {D : Set (P × ℝ × X)} {f : P × ℝ × X → X}
    (hD : IsOpen D) (hf : AnalyticOnNhd ℝ f D) (p₀ : P) (z : ℝ → X)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, z t) ∈ D)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (f (p₀, t, z t)) t) :
    FlowClaim D f p₀ z 1 := by
  have hch : ∀ c : Icc (0 : ℝ) 1, ∃ ρ : ℝ, ∃ Ψ : ((P × ℝ) × X) × ℝ → X, ∃ ρ' : ℝ,
      IsTimeChart D f ρ ((p₀, (c : ℝ)), z c) Ψ ∧ 0 < ρ' ∧ 2 * ρ' ≤ ρ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, dist t c < ρ' →
        ((p₀, t), z t) ∈ ball ((p₀, (c : ℝ)), z c) ρ := by
    intro c
    obtain ⟨ρ, Ψ, hchart⟩ := exists_timeChart hD hf (hroom c c.2)
    have hρ : 0 < ρ := hchart.1
    have hcw : ContinuousWithinAt (fun t => ((p₀, t), z t)) (Icc 0 1) c :=
      (continuousWithinAt_const.prodMk continuousWithinAt_id).prodMk
        (hz c c.2).continuousAt.continuousWithinAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcw ρ hρ
    refine ⟨ρ, Ψ, min δ (ρ / 2), hchart, lt_min hδ (by linarith), ?_, ?_⟩
    · linarith [min_le_right δ (ρ / 2)]
    · intro t ht hdist
      exact hball ht (lt_of_lt_of_le hdist (min_le_left _ _))
  choose ρ Ψ ρ' hchart hρ' hρρ' hnear using hch
  obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
    (c := fun c : Icc (0 : ℝ) 1 => ball (c : ℝ) (ρ' c)) (fun _ => isOpen_ball)
    (by
      intro t ht
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hρ' _)⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hlam
  have hMpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < lam := by
    simpa [Nat.cast_add, Nat.cast_one] using hn
  have key : ∀ k : ℕ, k ≤ n + 1 →
      FlowClaim D f p₀ z ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div]
      exact flowClaim_zero (hchart ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
    | succ k ih =>
      intro hk
      have hc := ih (by omega)
      have hkR : ((k : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      set M : ℝ := ((n + 1 : ℕ) : ℝ) with hM
      have hT' : 0 ≤ (k : ℝ) / M := div_nonneg (Nat.cast_nonneg k) hMpos.le
      have hT'1 : (k : ℝ) / M ≤ 1 := (div_le_one hMpos).2 (by linarith)
      have hT1 : ((k + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hMpos).2 (by push_cast; linarith)
      have hdiff : ((k + 1 : ℕ) : ℝ) / M = (k : ℝ) / M + 1 / M := by
        push_cast
        ring
      have hT'T : (k : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M := by
        rw [hdiff]
        have : 0 ≤ 1 / M := by positivity
        linarith
      obtain ⟨c, hcball⟩ := hleb ((k : ℝ) / M) ⟨hT', hT'1⟩
      have hT'c : (k : ℝ) / M ∈ ball (c : ℝ) (ρ' c) := hcball (mem_ball_self hlam)
      have hTc : ((k + 1 : ℕ) : ℝ) / M ∈ ball (c : ℝ) (ρ' c) := by
        apply hcball
        rw [mem_ball, hdiff, Real.dist_eq]
        have : 0 ≤ 1 / M := by positivity
        rw [show (k : ℝ) / M + 1 / M - (k : ℝ) / M = 1 / M by ring, abs_of_nonneg this]
        exact hstep
      have hlen : ((k + 1 : ℕ) : ℝ) / M - (k : ℝ) / M < ρ c := by
        rw [mem_ball, Real.dist_eq] at hT'c hTc
        have h1 := (abs_lt.mp hT'c).1
        have h2 := (abs_lt.mp hTc).2
        linarith [hρρ' c]
      exact flowClaim_step hf hroom hz hT' hT'T hT1 hc (hchart c)
        (hnear c _ ⟨hT', hT'1⟩ hT'c) hlen
  have h := key (n + 1) le_rfl
  rwa [div_self hMpos.ne'] at h

end Hilbert16.Flows
