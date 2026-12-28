import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/- Proof sketch. Set `s' := max s O.start + 1` and restrict `O` to the open region where `s' < z.re`.
On the forward real ray, each coordinate of `real_reference` agrees with the restriction of a holomorphic
coordinate, so every real jet is continuous there. The zero-th jet tends to the return germ and the positive
jets tend to zero. Each jet is bounded by continuity on a compact initial interval and its convergent tail;
sum these finitely many bounds. For the modulus, sum the tail suprema of the positive jet norms over
`Ici (max u s')`; these are nonnegative and tend to zero by `slow_jets`. -/
private theorem ordinaryJet_continuousAt {n : ℕ} {b : Space n} {N : ℕ}
    (O : OrdinaryTest n b N) (j : Fin n) (a : ℕ) {u : ℝ} (hu : O.start < u) :
    ContinuousAt (fun v => realJet a (fun w => (O.real_reference w j : ℂ)) v) u := by
  let f : ℂ → ℂ := fun z => O.value z j
  have hdom : (u : ℂ) ∈ O.domain :=
    O.forward_domain (u : ℂ) hu (by simpa using O.halfWidth_positive)
  have han : AnalyticAt ℂ f (u : ℂ) := by
    simpa [f] using analyticAt_pi_iff.mp (O.holomorphic (u : ℂ) hdom) j
  have hanR : AnalyticAt ℝ f (u : ℂ) := han.restrictScalars (𝕜 := ℝ)
  have hline : AnalyticAt ℝ (fun v : ℝ => f (v : ℂ)) u := by
    exact hanR.comp (Complex.ofRealCLM.analyticAt u)
  have hEq : (fun v : ℝ => (O.real_reference v j : ℂ)) =ᶠ[𝓝 u]
      fun v => f (v : ℂ) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    have hdom' : (v : ℂ) ∈ O.domain :=
      O.forward_domain (v : ℂ) hv (by simpa using O.halfWidth_positive)
    exact (congrFun (O.real_agreement v hdom') j).symm
  have href : AnalyticAt ℝ (fun v : ℝ => (O.real_reference v j : ℂ)) u :=
    hline.congr hEq.symm
  have hiter := href.iterated_deriv a
  exact hiter.continuousAt

private theorem ordinaryJet_tendsto {n : ℕ} {b : Space n} {N : ℕ}
    (O : OrdinaryTest n b N) (j : Fin n) (a : ℕ) (ha : a ≤ N) :
    ∃ L : ℂ, Tendsto (fun u => realJet a (fun v => (O.real_reference v j : ℂ)) u)
      atTop (𝓝 L) := by
  by_cases hzero : a = 0
  · subst a
    have hproj : Tendsto (fun x : ComplexSpace n => x j)
        (𝓝 (fun i => (b i : ℂ))) (𝓝 (b j : ℂ)) :=
      (continuous_apply j).continuousAt.tendsto
    have hval : Tendsto (fun u : ℝ => O.value (u : ℂ) j) atTop (𝓝 (b j : ℂ)) := by
      simpa [Function.comp_def] using hproj.comp O.return_to_germ
    have heq : (fun u : ℝ => realJet 0 (fun v => (O.real_reference v j : ℂ)) u) =ᶠ[atTop]
        fun u => O.value (u : ℂ) j := by
      filter_upwards [eventually_gt_atTop O.start] with u hu
      have hdom : (u : ℂ) ∈ O.domain :=
        O.forward_domain (u : ℂ) hu (by simpa using O.halfWidth_positive)
      simp only [realJet, Function.iterate_zero, id_eq]
      exact (congrFun (O.real_agreement u hdom) j).symm
    exact ⟨(b j : ℂ), Filter.Tendsto.congr' heq.symm hval⟩
  · exact ⟨0, O.slow_jets j a (Nat.pos_of_ne_zero hzero) ha⟩

private theorem ordinaryJet_boundedOnRay {n : ℕ} {b : Space n} {N : ℕ}
    (O : OrdinaryTest n b N) (j : Fin n) (a : ℕ) (ha : a ≤ N)
    (S : ℝ) (hS : O.start < S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, S ≤ u →
      ‖realJet a (fun v => (O.real_reference v j : ℂ)) u‖ ≤ C := by
  obtain ⟨L, hL⟩ := ordinaryJet_tendsto O j a ha
  have hnorm : Tendsto
      (fun u : ℝ => ‖realJet a (fun v => (O.real_reference v j : ℂ)) u‖)
      atTop (𝓝 ‖L‖) := hL.norm
  have htail : ∀ᶠ u in atTop,
      ‖realJet a (fun v => (O.real_reference v j : ℂ)) u‖ < ‖L‖ + 1 :=
    hnorm.eventually (Iio_mem_nhds (by linarith [norm_nonneg L]))
  obtain ⟨T, hT⟩ := eventually_atTop.mp htail
  let R : ℝ := max S T
  have hcompact : IsCompact (Icc S R) := isCompact_Icc
  have hcontinuous : ContinuousOn
      (fun u : ℝ => ‖realJet a (fun v => (O.real_reference v j : ℂ)) u‖) (Icc S R) := by
    intro u hu
    exact (continuous_norm.continuousAt.comp
      (ordinaryJet_continuousAt O j a (lt_of_lt_of_le hS hu.1))).continuousWithinAt
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hcontinuous
  refine ⟨max B (‖L‖ + 1), le_trans (by linarith [norm_nonneg L]) (le_max_right _ _), ?_⟩
  intro u hu
  by_cases huR : u ≤ R
  · exact le_trans (hB ⟨u, ⟨hu, huR⟩, rfl⟩) (le_max_left _ _)
  · have hRu : R < u := lt_of_not_ge huR
    have hTu : T ≤ u := le_trans (le_max_right S T) hRu.le
    exact le_trans (le_of_lt (hT u hTu)) (le_max_right _ _)

private theorem ordinaryJet_tailSup_tendsto {n : ℕ} {b : Space n} {N : ℕ}
    (O : OrdinaryTest n b N) (j : Fin n) (a : ℕ) (ha : 0 < a) (haN : a ≤ N)
    (S : ℝ) :
    Tendsto (fun u : ℝ => sSup
      ((fun v : ℝ => ‖realJet a (fun w => (O.real_reference w j : ℂ)) v‖) '' Ici (max u S)))
      atTop (𝓝 0) := by
  let q : ℝ → ℝ := fun u => sSup
    ((fun v : ℝ => ‖realJet a (fun w => (O.real_reference w j : ℂ)) v‖) '' Ici (max u S))
  have hq_nonneg (u : ℝ) : 0 ≤ q u := by
    dsimp [q]
    apply Real.sSup_nonneg
    rintro x ⟨v, hv, rfl⟩
    exact norm_nonneg _
  have hnorm : Tendsto
      (fun v : ℝ => ‖realJet a (fun w => (O.real_reference w j : ℂ)) v‖)
      atTop (𝓝 0) := by
    simpa using (O.slow_jets j a ha haN).norm
  have hq_lim : Tendsto q atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro x hx
      filter_upwards [] with u
      exact lt_of_lt_of_le hx (hq_nonneg u)
    · intro ε hε
      have hε' : 0 < ε / 2 := by linarith
      have hsmall : ∀ᶠ v in atTop,
          ‖realJet a (fun w => (O.real_reference w j : ℂ)) v‖ < ε / 2 :=
        hnorm.eventually (Iio_mem_nhds hε')
      obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
      filter_upwards [eventually_gt_atTop T] with u hu
      have hsup : q u ≤ ε / 2 := by
        dsimp [q]
        apply Real.sSup_le
        · rintro x ⟨v, hv, rfl⟩
          apply le_of_lt (hT v ?_)
          exact le_trans (le_of_lt hu) (le_trans (le_max_left u S) hv)
        · linarith
      exact lt_of_le_of_lt hsup (by linarith)
  simpa [q] using hq_lim

/-- An ordinary test far out, with bounded real jets and a vanishing modulus for
its positive real jets on all real points of its domain. -/
theorem OrdinaryTest.exists_late {n : ℕ} {b : Space n} {N : ℕ} (O : OrdinaryTest n b N)
    (s : ℝ) :
    ∃ O' : OrdinaryTest n b N, O'.value = O.value ∧ s ≤ O'.start ∧ O'.domain ⊆ O.domain ∧
      O'.halfWidth = O.halfWidth ∧
      (∃ M : ℝ, ∀ j (a : ℕ), a ≤ N → ∀ u : ℝ, (u : ℂ) ∈ O'.domain →
        ‖realJet a (fun v => (O'.real_reference v j : ℂ)) u‖ ≤ M) ∧
      ∃ μ : VanishingModulus, ∀ j (a : ℕ), 0 < a → a ≤ N → ∀ u : ℝ, (u : ℂ) ∈ O'.domain →
        ‖realJet a (fun v => (O'.real_reference v j : ℂ)) u‖ ≤ μ.value u := by
  classical
  let s' : ℝ := max s O.start + 1
  have hstart : O.start < s' := by
    dsimp [s']
    exact lt_add_of_le_of_pos (le_max_right s O.start) zero_lt_one
  have hs : s ≤ s' := by
    dsimp [s']
    exact le_trans (le_max_left s O.start) (le_add_of_nonneg_right (by norm_num))
  let O' : OrdinaryTest n b N :=
    { O with
      domain := O.domain ∩ {z : ℂ | s' < z.re}
      domain_open := O.domain_open.inter (isOpen_lt continuous_const Complex.continuous_re)
      holomorphic := O.holomorphic.mono (by intro z hz; exact hz.1)
      real_symmetric := fun z hz hzs => O.real_symmetric z hz.1 hzs.1
      start := s'
      real_agreement := fun u hu => O.real_agreement u hu.1
      forward_domain := fun z hz hw =>
        ⟨O.forward_domain z (lt_trans hstart hz) hw, by simpa using hz⟩ }
  let J : Fin n → ℕ → ℝ → ℂ :=
    fun j a u => realJet a (fun v => (O.real_reference v j : ℂ)) u
  have hboundExists : ∀ j (a : ℕ), a ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, s' ≤ u → ‖J j a u‖ ≤ C := by
    intro j a ha
    obtain ⟨C, hC0, hC⟩ := ordinaryJet_boundedOnRay O j a ha s' hstart
    refine ⟨C, hC0, ?_⟩
    intro u hu
    exact hC u hu
  let bound : Fin n → ℕ → ℝ := fun j a =>
    if ha : a ≤ N then Classical.choose (hboundExists j a ha) else 0
  have hbound_nonneg : ∀ j a, 0 ≤ bound j a := by
    intro j a
    dsimp [bound]
    split_ifs with ha
    · exact (Classical.choose_spec (hboundExists j a ha)).1
    · exact le_rfl
  have hbound_ray : ∀ j a, a ≤ N → ∀ u : ℝ, s' ≤ u → ‖J j a u‖ ≤ bound j a := by
    intro j a ha u hu
    dsimp [bound]
    rw [dite_eq_left ha]
    exact (Classical.choose_spec (hboundExists j a ha)).2 u hu
  let M : ℝ := ∑ j : Fin n, ∑ a ∈ Finset.range (N + 1), bound j a
  have hinner_nonneg (j : Fin n) :
      0 ≤ ∑ a ∈ Finset.range (N + 1), bound j a :=
    Finset.sum_nonneg fun a ha => hbound_nonneg j a
  have hbound_le_M : ∀ j a, a ≤ N → bound j a ≤ M := by
    intro j a ha
    dsimp [M]
    calc
      bound j a ≤ ∑ a' ∈ Finset.range (N + 1), bound j a' :=
        Finset.single_le_sum (fun a' ha' => hbound_nonneg j a')
          (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
      _ ≤ ∑ j' : Fin n, ∑ a' ∈ Finset.range (N + 1), bound j' a' :=
        Finset.single_le_sum (fun j' hj' => hinner_nonneg j') (Finset.mem_univ j)
  let tailSup : Fin n → ℕ → ℝ → ℝ := fun j a u => sSup
    ((fun v : ℝ => ‖J j a v‖) '' Ici (max u s'))
  have htail_nonneg : ∀ j a u, 0 ≤ tailSup j a u := by
    intro j a u
    dsimp [tailSup]
    apply Real.sSup_nonneg
    rintro x ⟨v, hv, rfl⟩
    exact norm_nonneg _
  have hjet_le_tailSup : ∀ j a, a ≤ N → ∀ u : ℝ, s' ≤ u →
      ‖J j a u‖ ≤ tailSup j a u := by
    intro j a ha u hu
    dsimp [tailSup]
    apply le_csSup
    · refine ⟨bound j a, ?_⟩
      rintro x ⟨v, hv, rfl⟩
      exact hbound_ray j a ha v (le_trans (le_max_right u s') hv)
    · refine ⟨u, ?_, rfl⟩
      exact max_le le_rfl hu
  have hterm : ∀ j a, a ∈ Finset.range (N + 1) →
      Tendsto (fun u : ℝ => if 0 < a then tailSup j a u else 0) atTop (𝓝 0) := by
    intro j a ha
    by_cases hp : 0 < a
    · have haN : a ≤ N := by
        have := Finset.mem_range.mp ha
        omega
      simpa [hp] using ordinaryJet_tailSup_tendsto O j a hp haN s'
    · simp [hp]
  have hinner : ∀ j : Fin n, Tendsto
      (fun u : ℝ => ∑ a ∈ Finset.range (N + 1),
        if 0 < a then tailSup j a u else 0) atTop (𝓝 0) := by
    intro j
    simpa using (tendsto_finsetSum (s := Finset.range (N + 1)) (x := atTop)
      (a := fun _ : ℕ => (0 : ℝ))
      (f := fun a u => if 0 < a then tailSup j a u else 0)
      (fun a ha => hterm j a ha))
  have hmu_tendsto : Tendsto
      (fun u : ℝ => ∑ j : Fin n, ∑ a ∈ Finset.range (N + 1),
        if 0 < a then tailSup j a u else 0) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (s := Finset.univ) (x := atTop)
      (a := fun _ : Fin n => (0 : ℝ))
      (f := fun j u => ∑ a ∈ Finset.range (N + 1),
        if 0 < a then tailSup j a u else 0)
      (fun j hj => hinner j))
  let μ : VanishingModulus :=
    { value := fun u => ∑ j : Fin n, ∑ a ∈ Finset.range (N + 1),
        if 0 < a then tailSup j a u else 0
      nonnegative := by
        intro u
        apply Finset.sum_nonneg
        intro j hj
        apply Finset.sum_nonneg
        intro a ha
        by_cases hp : 0 < a
        · simpa [hp] using htail_nonneg j a u
        · simp [hp]
      tends_zero := hmu_tendsto }
  have hterm_nonneg (u : ℝ) (j : Fin n) (a : ℕ) :
      0 ≤ if 0 < a then tailSup j a u else 0 := by
    by_cases hp : 0 < a
    · simpa [hp] using htail_nonneg j a u
    · simp [hp]
  have hinner_modulus_nonneg (u : ℝ) (j : Fin n) :
      0 ≤ ∑ a ∈ Finset.range (N + 1), if 0 < a then tailSup j a u else 0 :=
    Finset.sum_nonneg fun a ha => hterm_nonneg u j a
  have htail_le_modulus : ∀ j a, 0 < a → a ≤ N → ∀ u : ℝ,
      tailSup j a u ≤ μ.value u := by
    intro j a haPos haN u
    change tailSup j a u ≤
      ∑ j' : Fin n, ∑ a' ∈ Finset.range (N + 1),
        if 0 < a' then tailSup j' a' u else 0
    have haRange : a ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le haN)
    calc
      tailSup j a u = (if 0 < a then tailSup j a u else 0) := by simp [haPos]
      _ ≤ ∑ a' ∈ Finset.range (N + 1), if 0 < a' then tailSup j a' u else 0 :=
        Finset.single_le_sum (fun a' ha' => hterm_nonneg u j a') haRange
      _ ≤ ∑ j' : Fin n, ∑ a' ∈ Finset.range (N + 1),
          if 0 < a' then tailSup j' a' u else 0 :=
        Finset.single_le_sum (fun j' hj' => hinner_modulus_nonneg u j') (Finset.mem_univ j)
  refine ⟨O', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · exact hs
  · exact fun z hz => hz.1
  · rfl
  · refine ⟨M, ?_⟩
    intro j a ha u hu
    change ‖J j a u‖ ≤ M
    change (u : ℂ) ∈ O.domain ∩ {z : ℂ | s' < z.re} at hu
    have hu' : s' < u := by simpa using hu.2
    exact (hbound_ray j a ha u hu'.le).trans (hbound_le_M j a ha)
  · refine ⟨μ, ?_⟩
    intro j a haPos haN u hu
    change ‖J j a u‖ ≤ μ.value u
    change (u : ℂ) ∈ O.domain ∩ {z : ℂ | s' < z.re} at hu
    have hu' : s' < u := by simpa using hu.2
    exact (hjet_le_tailSup j a haN u hu'.le).trans (htail_le_modulus j a haPos haN u)

end Hilbert16.OneRateLayers.PathSupply
