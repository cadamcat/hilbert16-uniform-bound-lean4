import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalRecords.FlagPacketStatements
import Hilbert16.TerminalRecords.PrimitiveTransport
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-!
# Common flag packets of unbounded terminal records

A divergent enlarged terminal graph compiles to one saturated independent
flag carrying actual residual packets, current leading monomials, a positive
sum of squares, and a recoverable original free input. The proof builds the
flag from the divergent coordinates, routes every primitive call, compiles
the finite residual expressions through the packet calculus, normalizes, and
recovers the free input. Sources: `11-counting.tex:838-879`;
`02-flags.tex:92-188`; `10-terminal.tex:846-946`.
-/

noncomputable section

namespace Hilbert16.TerminalRecords

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

/-- A divergent terminal graph supplies linear flag reduction input: the
appended enlarged points along its subsequence. -/
theorem divergentLinearReduction {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) :
    Nonempty (LinearFlagReduction (fun q => Fin.append
      (sequence (T.subsequence q))
      (T.graph.branch (sequence (T.subsequence q))))) :=
  Packages.flag_linear_reduction _

#print axioms divergentLinearReduction

/-- One-dimensional classification: every real sequence has a convergent
subsequence or an absolute-divergent subsequence. -/
theorem oneDimClassification (y : ℕ → ℝ) :
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ L : ℝ, Tendsto (fun q => y (σ q)) atTop (𝓝 L)) ∨
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun q => |y (σ q)|) atTop atTop) := by
  classical
  by_cases hbdd : ∃ B, ∀ n, |y n| ≤ B
  · obtain ⟨B, hB⟩ := hbdd
    obtain ⟨L, -, σ, hσ, hL⟩ := IsCompact.tendsto_subseq
      (isCompact_closedBall (0 : ℝ) B)
      (fun n => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hB n)
    exact Or.inl ⟨σ, hσ, L, hL⟩
  · have hub : ∀ B, ∃ n, B ≤ |y n| := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨B, hB⟩ := hcon
      exact hbdd ⟨B, fun n => le_of_lt (hB n)⟩
    obtain ⟨σ, hσ, hdiv⟩ := realDivergentSubsequence y hub
    exact Or.inr ⟨σ, hσ, hdiv⟩

/-- Per-coordinate classification along one common subsequence, by nested
refinement over the finitely many coordinates. -/
theorem coordinateClassification_proof :
    Hilbert16.TerminalRecords.CoordinateClassificationStatement := by
  classical
  intro N Z
  have aux : ∀ (l : List (Fin N)) (ρ : ℕ → ℕ), StrictMono ρ →
      ∃ ρ' : ℕ → ℕ, StrictMono ρ' ∧
        ∀ i ∈ l, (∃ L : ℝ, Tendsto (fun q => Z (ρ' q) i) atTop (𝓝 L)) ∨
          (Tendsto (fun q => |Z (ρ' q) i|) atTop atTop) := by
    intro l
    induction l with
    | nil =>
        intro ρ hρ
        exact ⟨ρ, hρ, fun i hi => absurd hi (by simp)⟩
    | cons j rest ih =>
        intro ρ hρ
        obtain ⟨ρ₁, hρ₁, hdata₁⟩ := ih ρ hρ
        rcases oneDimClassification (fun q => Z (ρ₁ q) j) with ⟨σ', hσ', L, hL⟩ | ⟨σ', hσ', hdiv⟩
        · refine ⟨ρ₁ ∘ σ', (fun i k hik => hρ₁ (hσ' hik)), fun k hk => ?_⟩
          by_cases hjk : k = j
          · subst hjk
            exact Or.inl ⟨L, hL⟩
          · have hk' : k ∈ rest := by simpa [hjk] using hk
            rcases hdata₁ k hk' with ⟨Lk, hLk⟩ | hdivk
            · exact Or.inl ⟨Lk, hLk.comp hσ'.tendsto_atTop⟩
            · exact Or.inr (hdivk.comp hσ'.tendsto_atTop)
        · refine ⟨ρ₁ ∘ σ', (fun i k hik => hρ₁ (hσ' hik)), fun k hk => ?_⟩
          by_cases hjk : k = j
          · subst hjk
            exact Or.inr hdiv
          · have hk' : k ∈ rest := by simpa [hjk] using hk
            rcases hdata₁ k hk' with ⟨Lk, hLk⟩ | hdivk
            · exact Or.inl ⟨Lk, hLk.comp hσ'.tendsto_atTop⟩
            · exact Or.inr (hdivk.comp hσ'.tendsto_atTop)
  obtain ⟨σ, hσ, hdata⟩ := aux Finset.univ.toList id strictMono_id
  exact ⟨σ, hσ, fun i => hdata i (Finset.mem_toList.mpr (Finset.mem_univ i))⟩

#print axioms coordinateClassification_proof

/-- Pairwise ratio refinement along one common subsequence, by nested
refinement over the finitely many pairs. Convergent and divergent tails
both reindex by composition. -/
theorem ratioRefinement_proof :
    Hilbert16.TerminalRecords.RatioRefinementStatement := by
  classical
  intro N Z
  have aux : ∀ (l : List (Fin N × Fin N)) (ρ : ℕ → ℕ), StrictMono ρ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∀ i j : Fin N, (i, j) ∈ l →
          (∃ L : ℝ, Tendsto (fun q => Z ((ρ ∘ τ) q) i / Z ((ρ ∘ τ) q) j)
            atTop (𝓝 L)) ∨
          (Tendsto (fun q => |Z ((ρ ∘ τ) q) i / Z ((ρ ∘ τ) q) j|)
            atTop atTop) := by
    intro l
    induction l with
    | nil =>
        intro ρ hρ
        exact ⟨id, strictMono_id, fun i j hab => absurd hab (by simp)⟩
    | cons p rest ih =>
        intro ρ hρ
        obtain ⟨i, j⟩ := p
        obtain ⟨ρ₁, hρ₁, hdata₁⟩ := ih ρ hρ
        rcases oneDimClassification
            (fun q => Z ((ρ ∘ ρ₁) q) i / Z ((ρ ∘ ρ₁) q) j) with
          ⟨σ', hσ', L, hL⟩ | ⟨σ', hσ', hdiv⟩
        · refine ⟨ρ₁ ∘ σ', (fun a b hab => hρ₁ (hσ' hab)),
            fun a b hab => ?_⟩
          by_cases hp : (a, b) = (i, j)
          · have ha : a = i := congrArg Prod.fst hp
            have hb : b = j := congrArg Prod.snd hp
            rw [ha, hb]
            exact Or.inl ⟨L, hL⟩
          · have hr : (a, b) ∈ rest := by simpa [hp] using hab
            rcases hdata₁ a b hr with ⟨Lk, hLk⟩ | hdivk
            · exact Or.inl ⟨Lk, hLk.comp hσ'.tendsto_atTop⟩
            · exact Or.inr (hdivk.comp hσ'.tendsto_atTop)
        · refine ⟨ρ₁ ∘ σ', (fun a b hab => hρ₁ (hσ' hab)),
            fun a b hab => ?_⟩
          by_cases hp : (a, b) = (i, j)
          · have ha : a = i := congrArg Prod.fst hp
            have hb : b = j := congrArg Prod.snd hp
            rw [ha, hb]
            exact Or.inr hdiv
          · have hr : (a, b) ∈ rest := by simpa [hp] using hab
            rcases hdata₁ a b hr with ⟨Lk, hLk⟩ | hdivk
            · exact Or.inl ⟨Lk, hLk.comp hσ'.tendsto_atTop⟩
            · exact Or.inr (hdivk.comp hσ'.tendsto_atTop)
  have hlist : ∀ (p : Fin N × Fin N), p ∈
      (Finset.univ.product Finset.univ).toList := by
    intro p
    simp
  obtain ⟨τ, hτ, hdata⟩ := aux (Finset.univ.product Finset.univ).toList id
    strictMono_id
  exact ⟨τ, hτ, fun i j => hdata i j (hlist _)⟩

#print axioms ratioRefinement_proof

/-- Rate trichotomy from ratio refinement, splitting convergent limits at
zero by classical comparison. -/
theorem ratioTrichotomy_proof :
    Hilbert16.TerminalRecords.RatioTrichotomyStatement := by
  classical
  intro N Z
  obtain ⟨τ, hτ, hdata⟩ := ratioRefinement_proof Z
  refine ⟨τ, hτ, fun i j => ?_⟩
  rcases hdata i j with ⟨L, hL⟩ | hdiv
  · by_cases hL0 : L = 0
    · subst hL0
      exact Or.inl hL
    · exact Or.inr (Or.inl ⟨L, hL0, hL⟩)
  · exact Or.inr (Or.inr hdiv)

#print axioms ratioTrichotomy_proof

/-- Same-rate comparison is transitive: nonzero-limit ratios compose, using
eventual nonvanishing of divergent denominators. -/
theorem sameRate_transitive {N : ℕ} {Z : ℕ → Space N} {D : Finset (Fin N)}
    (hD : ∀ i ∈ D, Tendsto (fun q => |Z q i|) atTop atTop)
    {i j k : Fin N} (hj : j ∈ D) (hk : k ∈ D)
    {Lij Ljk : ℝ} (hij : Tendsto (fun q => Z q i / Z q j) atTop (𝓝 Lij))
    (hjk : Tendsto (fun q => Z q j / Z q k) atTop (𝓝 Ljk)) :
    Tendsto (fun q => Z q i / Z q k) atTop (𝓝 (Lij * Ljk)) := by
  have hne : ∀ᶠ q in atTop, Z q j ≠ 0 ∧ Z q k ≠ 0 := by
    filter_upwards [(hD j hj).eventually (eventually_gt_atTop 0),
      (hD k hk).eventually (eventually_gt_atTop 0)] with q hq hq'
    exact ⟨abs_pos.mp hq, abs_pos.mp hq'⟩
  have heq : (fun q => Z q i / Z q k) =ᶠ[atTop]
      ((fun q => Z q i / Z q j) * (fun q => Z q j / Z q k)) := by
    filter_upwards [hne] with q hq
    obtain ⟨hjq, hkq⟩ := hq
    simp only [Pi.mul_apply]
    field_simp
  exact (hij.mul hjk).congr' heq.symm

#print axioms sameRate_transitive

/-- Self-ratios of divergent coordinates converge to one. -/
theorem ratioSelf_converges {N : ℕ} {Z : ℕ → Space N} {c : Fin N}
    (hdiv : Tendsto (fun q => |Z q c|) atTop atTop) :
    Tendsto (fun q => Z q c / Z q c) atTop (𝓝 1) := by
  have hne : ∀ᶠ q in atTop, Z q c ≠ 0 := by
    filter_upwards [hdiv.eventually (eventually_gt_atTop 0)] with q hq
    exact abs_pos.mp hq
  have heq : (fun _ => (1 : ℝ)) =ᶠ[atTop] (fun q => Z q c / Z q c) := by
    filter_upwards [hne] with q hq
    exact (div_self hq).symm
  exact Filter.Tendsto.congr' heq tendsto_const_nhds

/-- Greedy rate grouping: divergent coordinates join the first comparable
representative scale or start a new one; convergent ones stay ordinary.
Representatives are pairwise strictly separated. -/
theorem rateGrouping_proof :
    Hilbert16.TerminalRecords.RateGroupingStatement := by
  classical
  intro N Z
  -- Classify, then refine ratios:
  obtain ⟨σ₀, hσ₀, hclass₀⟩ := coordinateClassification_proof Z
  obtain ⟨τ, hτ, hratios⟩ := ratioRefinement_proof (Z ∘ σ₀)
  -- Work along σ := σ₀ ∘ τ with reindexed data:
  have hclass : ∀ c, (∃ L, Tendsto (fun q => Z ((σ₀ ∘ τ) q) c) atTop (𝓝 L)) ∨
      (Tendsto (fun q => |Z ((σ₀ ∘ τ) q) c|) atTop atTop) := by
    intro c
    rcases hclass₀ c with ⟨L, hL⟩ | hdiv
    · exact Or.inl ⟨L, hL.comp hτ.tendsto_atTop⟩
    · exact Or.inr (hdiv.comp hτ.tendsto_atTop)
  -- hratios already along (Z ∘ σ₀) ∘ τ = Z ∘ (σ₀ ∘ τ) up to defeq.
  -- Greedy over coordinates:
  have greedy : ∀ (l : List (Fin N)), l.Nodup →
      ∃ (reps : Finset (Fin N)) (assign : Fin N → Fin N),
        (∀ r ∈ reps, Tendsto (fun q => |Z ((σ₀ ∘ τ) q) r|) atTop atTop) ∧
        (∀ c ∈ l, (∃ L, Tendsto (fun q => Z ((σ₀ ∘ τ) q) c) atTop (𝓝 L)) ∨
          (assign c ∈ reps ∧
            ∃ L, Tendsto (fun q => Z ((σ₀ ∘ τ) q) c / Z ((σ₀ ∘ τ) q) (assign c))
              atTop (𝓝 L))) ∧
        (∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ →
          Tendsto (fun q => |Z ((σ₀ ∘ τ) q) r₁ / Z ((σ₀ ∘ τ) q) r₂|) atTop atTop ∨
          Tendsto (fun q => |Z ((σ₀ ∘ τ) q) r₂ / Z ((σ₀ ∘ τ) q) r₁|) atTop atTop) := by
    intro l
    induction l with
    | nil =>
        intro _
        exact ⟨∅, id, fun r hr => absurd hr (by simp),
          fun c hc => absurd hc (by simp), fun r₁ hr₁ => absurd hr₁ (by simp)⟩
    | cons c rest ih =>
        intro hl
        have hlnodup : rest.Nodup := (List.nodup_cons.mp hl).2
        have hcnot : c ∉ rest := (List.nodup_cons.mp hl).1
        obtain ⟨reps, assign, hrepdiv, hassign, hpair⟩ := ih hlnodup
        rcases hclass c with ⟨L, hL⟩ | hdiv
        · -- Convergent: ordinary-direct, keep grouping.
          refine ⟨reps, assign, hrepdiv, fun k hk => ?_, hpair⟩
          rcases List.mem_cons.mp hk with rfl | hkr
          · exact Or.inl ⟨L, hL⟩
          · exact hassign k hkr
        · -- Divergent: merge or new representative.
          by_cases hmerge : ∃ r ∈ reps,
            (∃ L, Tendsto (fun q => Z ((σ₀ ∘ τ) q) c / Z ((σ₀ ∘ τ) q) r)
              atTop (𝓝 L))
          · obtain ⟨rstar, hrstar, Lstar, hLstar⟩ := hmerge
            refine ⟨reps, Function.update assign c rstar,
              hrepdiv, fun k hk => ?_, hpair⟩
            rcases List.mem_cons.mp hk with hk_eq | hkr
            · subst hk_eq
              refine Or.inr ⟨?_, Lstar, ?_⟩
              · simp only [Function.update_self]
                exact hrstar
              · simp only [Function.update_self]
                exact hLstar
            · have hkc : k ≠ c := fun heq => hcnot (heq ▸ hkr)
              have hupd : Function.update assign c rstar k = assign k :=
                Function.update_of_ne hkc _ _
              rcases hassign k hkr with hconv | ⟨hmem, L0, hL0⟩
              · exact Or.inl hconv
              · refine Or.inr ⟨?_, L0, ?_⟩
                · rw [hupd]
                  exact hmem
                · rw [hupd]
                  exact hL0
          · -- New representative: all ratios vs existing reps diverge.
            refine ⟨reps ∪ {c},
              Function.update assign c c, ?_, fun k hk => ?_, ?_⟩
            · intro r hr
              rcases Finset.mem_union.mp hr with hr | hr
              · exact hrepdiv r hr
              · have hrc : r = c := Finset.mem_singleton.mp hr
                rw [hrc]
                exact hdiv
            · rcases List.mem_cons.mp hk with hk_eq | hkr
              · rw [hk_eq]
                refine Or.inr ⟨?_, 1, ?_⟩
                · simp only [Function.update_self]
                  exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self c))
                · -- self-ratio → 1 (eventual nonvanishing from divergence)
                  have hself := ratioSelf_converges (N := N) (Z := fun q => Z ((σ₀ ∘ τ) q)) hdiv
                  simp only [Function.update_self]
                  exact hself
              · have hkc : k ≠ c := fun heq => hcnot (heq ▸ hkr)
                have hupd : Function.update assign c c k = assign k :=
                  Function.update_of_ne hkc _ _
                rcases hassign k hkr with hconv | ⟨hmem, L0, hL0⟩
                · exact Or.inl hconv
                · refine Or.inr ⟨?_, L0, ?_⟩
                  · rw [hupd]
                    exact Finset.mem_union.mpr (Or.inl hmem)
                  · rw [hupd]
                    exact hL0
            · intro r₁ hr₁ r₂ hr₂ hne
              rcases Finset.mem_union.mp hr₁ with hr₁old | hr₁new
              · rcases Finset.mem_union.mp hr₂ with hr₂old | hr₂new
                · exact hpair r₁ hr₁old r₂ hr₂old hne
                · have hr₂c : r₂ = c := Finset.mem_singleton.mp hr₂new
                  rw [hr₂c] at hne ⊢
                  -- r₁ old rep, c new: ratio diverges one way (from hmerge-no)
                  have hnc : ¬ (∃ L, Tendsto
                      (fun q => Z ((σ₀ ∘ τ) q) c / Z ((σ₀ ∘ τ) q) r₁) atTop (𝓝 L)) := by
                    intro hcon
                    obtain ⟨L, hLr⟩ := hcon
                    exact hmerge ⟨r₁, hr₁old, L, hLr⟩
                  rcases hratios c r₁ with ⟨L, hLr⟩ | hdivr
                  · exact absurd ⟨L, hLr⟩ hnc
                  · exact Or.inr hdivr
              · have hr₁c : r₁ = c := Finset.mem_singleton.mp hr₁new
                rw [hr₁c] at hne ⊢
                rcases Finset.mem_union.mp hr₂ with hr₂old | hr₂new
                · have hnc : ¬ (∃ L, Tendsto
                      (fun q => Z ((σ₀ ∘ τ) q) c / Z ((σ₀ ∘ τ) q) r₂) atTop (𝓝 L)) := by
                    intro hcon
                    obtain ⟨L, hLr⟩ := hcon
                    exact hmerge ⟨r₂, hr₂old, L, hLr⟩
                  rcases hratios c r₂ with ⟨L, hLr⟩ | hdivr
                  · exact absurd ⟨L, hLr⟩ hnc
                  · exact Or.inl hdivr
                · have hr₂c : r₂ = c := Finset.mem_singleton.mp hr₂new
                  rw [hr₂c] at hne
                  exact absurd rfl hne
  obtain ⟨reps, assign, hrepdiv, hassign, hpair⟩ :=
    greedy Finset.univ.toList (Finset.nodup_toList _)
  exact ⟨σ₀ ∘ τ, (fun i k hik => hσ₀ (hτ hik)), reps, assign, hrepdiv,
    (fun c => hassign c (Finset.mem_toList.mpr (Finset.mem_univ c))), hpair⟩

#print axioms rateGrouping_proof

/-- Divergent absolute values admit a strictly increasing subsequence, in
both indices and values. Successive maxima give distinct reference values,
keeping flag-domain balls and their affine images disjoint. -/
theorem increasingSubsequence_proof :
    Hilbert16.TerminalRecords.IncreasingSubsequenceStatement := by
  classical
  intro N Z c hdiv
  have hex : ∀ m, ∃ k, m < k ∧ |Z m c| < |Z k c| := by
    intro m
    have hev1 : ∀ᶠ k in atTop, m < k := eventually_gt_atTop m
    have hev2 : ∀ᶠ k in atTop, |Z m c| < |Z k c| :=
      hdiv.eventually (eventually_gt_atTop _)
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    exact ⟨k, hk1, hk2⟩
  let next : ℕ → ℕ := fun m => Nat.find (hex m)
  have hnext_gt : ∀ m, m < next m := fun m => (Nat.find_spec (hex m)).1
  have hnext_lt : ∀ m, |Z m c| < |Z (next m) c| :=
    fun m => (Nat.find_spec (hex m)).2
  let σ : ℕ → ℕ := fun n => next^[n] 0
  have hσ_succ : ∀ n, σ (n + 1) = next (σ n) :=
    fun n => Function.iterate_succ_apply' next n 0
  have hσ_lt : ∀ n, σ n < σ (n + 1) := by
    intro n
    rw [hσ_succ n]
    exact hnext_gt (σ n)
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ hσ_lt
  have hs_lt : ∀ n, |Z (σ n) c| < |Z (σ (n + 1)) c| := by
    intro n
    rw [hσ_succ n]
    exact hnext_lt (σ n)
  have hs_mono : StrictMono (fun q => |Z (σ q) c|) :=
    strictMono_nat_of_lt_succ hs_lt
  exact ⟨σ, hσ_mono, hs_mono⟩

#print axioms increasingSubsequence_proof

/-- Explicit all-free single-scale signature with zero coefficients. -/
theorem singleScaleSignature_proof :
    Hilbert16.TerminalRecords.SingleScaleSignatureStatement := by
  refine ⟨⟨(OrderIso.refl _).toOrderEmbedding, fun _ _ => 0, fun _ _ _ => rfl, ?_⟩, ?_⟩
  · intro i hi
    have hmem : i ∈ Set.range ((OrderIso.refl (Fin 1)).toOrderEmbedding) :=
      ⟨i, rfl⟩
    exact absurd hmem hi
  · intro i
    exact ⟨i, rfl⟩

#print axioms singleScaleSignature_proof

/-- One divergent scale with zero background is automatically saturated:
no pairs exist for hierarchy, and no dependent nodes exist for the cut. -/
theorem singleScaleFlagSequence_proof :
    Hilbert16.TerminalRecords.SingleScaleFlagSequenceStatement := by
  classical
  intro F hall N Z c hdiv
  refine ⟨⟨fun q _ => |Z q c| + 1, ?_, ?_, ?_, fun _ => 0, 0, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro q i
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  · intro i
    have : (fun q => (fun _ => |Z q c| + 1 : Space 1) i) =
        (fun q => |Z q c| + 1) := rfl
    rw [this]
    exact tendsto_atTop_add_const_right atTop 1 hdiv
  · intro i j h
    have hi0 : i = 0 := Subsingleton.elim _ _
    have hj0 : j = 0 := Subsingleton.elim _ _
    rw [hi0, hj0] at h
    exact absurd h (lt_irrefl _)
  · exact tendsto_const_nhds
  · intro q i hi
    exact absurd (hall i) hi
  · constructor
    · intro i j h
      have hi0 : i = 0 := Subsingleton.elim _ _
      have hj0 : j = 0 := Subsingleton.elim _ _
      rw [hi0, hj0] at h
      exact absurd h (lt_irrefl _)
    · intro i j hi _ _
      exact absurd (hall i) hi
  · intro q
    rfl
  · intro q
    rfl

#print axioms singleScaleFlagSequence_proof

/-- Identity scales on a positive free ray with constant-zero backgrounds
give real flag coordinates over no ordinary variables. -/
theorem singleScaleCoordinates_proof :
    Hilbert16.TerminalRecords.SingleScaleCoordinatesStatement := by
  classical
  intro N Z c hdiv
  obtain ⟨F, hall⟩ := Hilbert16.TerminalRecords.singleScaleSignature_proof
  obtain ⟨flag, hsat, hscale, hbg⟩ :=
    Hilbert16.TerminalRecords.singleScaleFlagSequence_proof F hall Z c hdiv
  refine ⟨F, 0, ⟨Set.univ, isOpen_univ, Set.mem_univ _,
    (fun S : Space 1 => S ⟨0, by omega⟩) ⁻¹' Set.Ioi 0,
    isOpen_Ioi.preimage (continuous_apply _),
    id, analyticOnNhd_id, fun _ _ => 0, analyticOnNhd_const, 1, zero_lt_one,
    ?_, ?_, ?_, ?_, fun q => fun _ => |Z q c| + 1, ?_, ?_, ?_, flag, hsat, ?_, ?_⟩,
    hsat, hscale, fun q => rfl⟩
  · intro t _
    simp
  · intro t _ S hS i
    have hi : i = Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
    rw [hi]
    show 0 < (Fin.append t S) (Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1))
    rw [Fin.append_right]
    exact hS
  · intro t _ S _hS j
    have hfree : F.freeNode j = j := Subsingleton.elim _ _
    have hj : j = (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
    have hi : F.freeNode j = Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1) := by
      rw [hfree, hj]
      rfl
    rw [hi]
    show (Fin.append t S) (Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1)) = S j
    rw [Fin.append_right, hj]
  · intro t _ S _hS i hi
    exact absurd (hall i) hi
  · intro q
    trivial
  · intro q
    have : 0 < |Z q c| + 1 :=
      add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    simpa using this
  · have hlim : (fun q => (fun j : Fin 0 => (fun q_ => fun _ => |Z q_ c| + 1 : ℕ → Space 1) q (Fin.castAdd 1 j))) = fun _ => (0 : Space 0) := by
      funext q
      exact Subsingleton.elim _ _
    rw [hlim]
    exact tendsto_const_nhds
  · intro q
    funext i
    have hi0 : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
    rw [hi0, hscale q]
    rfl
  · intro q
    rw [hbg q]
    rfl

#print axioms singleScaleCoordinates_proof

/-- Total-zero sequences put graph points into the terminal domain via the
zero-germ equivalence. -/
theorem graphPointsInDomain_proof :
    Hilbert16.TerminalRecords.GraphPointsInDomainStatement := by
  intro a n m extra S G sequence T hzero q
  obtain ⟨U, _, hmemU, hiff⟩ := T.zero_germ q
  have hbase : sequence (T.subsequence q) ∈ T.graph.base :=
    T.admissible q
  have hzero' : sequence (T.subsequence q) ∈ G.zeros :=
    hzero (T.subsequence q)
  have himg : Fin.append (sequence (T.subsequence q))
      (T.graph.branch (sequence (T.subsequence q))) ∈
      (fun x => Fin.append x (T.graph.branch x)) '' (G.zeros ∩ T.graph.base) := by
    refine ⟨sequence (T.subsequence q), ⟨hzero', hbase⟩, rfl⟩
  have hUmem : Fin.append (sequence (T.subsequence q))
      (T.graph.branch (sequence (T.subsequence q))) ∈ U := hmemU
  have hleft := (hiff _ hUmem).mpr himg
  exact hleft.1

#print axioms graphPointsInDomain_proof

/-- Gaps give disjoint positive balls: radii below a quarter of the minimum
of the center and adjacent gaps stay positive and disjoint. -/
theorem disjointPositiveBalls_proof :
    Hilbert16.TerminalRecords.DisjointPositiveBallsStatement := by
  classical
  intro s hsmono hsdiv hpos
  have hgap : ∀ n, 0 < s (n + 1) - s n :=
    fun n => sub_pos.mpr (hsmono (Nat.lt_succ_self n))
  have hmono : Monotone s := hsmono.monotone
  let r : ℕ → ℝ
    | 0 => min (s 0) (s 1 - s 0) / 4
    | (n + 1) => min (s (n + 1)) (min (s (n + 1) - s n) (s (n + 2) - s (n + 1))) / 4
  have hrpos : ∀ q, 0 < r q := by
    intro q
    cases q with
    | zero =>
      show 0 < min (s 0) (s 1 - s 0) / 4
      exact div_pos (lt_min (hpos 0) (hgap 0)) (by norm_num)
    | succ n =>
      show 0 < min (s (n + 1)) (min (s (n + 1) - s n) (s (n + 2) - s (n + 1))) / 4
      exact div_pos (lt_min (hpos _) (lt_min (hgap _) (hgap _))) (by norm_num)
  have hplt : ∀ q, r q < s q / 2 := by
    intro q
    cases q with
    | zero =>
      show min (s 0) (s 1 - s 0) / 4 < s 0 / 2
      have hle : min (s 0) (s 1 - s 0) ≤ s 0 := min_le_left _ _
      have h0 : 0 < s 0 := hpos 0
      linarith
    | succ n =>
      show min (s (n + 1)) (min (s (n + 1) - s n) (s (n + 2) - s (n + 1))) / 4 < s (n + 1) / 2
      have hle : min (s (n + 1)) (min (s (n + 1) - s n) (s (n + 2) - s (n + 1))) ≤ s (n + 1) :=
        min_le_left _ _
      have h0 : 0 < s (n + 1) := hpos _
      linarith
  have hgap_le : ∀ q, r q < (s (q + 1) - s q) / 3 := by
    intro q
    cases q with
    | zero =>
      show min (s 0) (s 1 - s 0) / 4 < (s (0 + 1) - s 0) / 3
      have hle : min (s 0) (s 1 - s 0) ≤ s 1 - s 0 := min_le_right _ _
      have hg : 0 < s 1 - s 0 := hgap 0
      linarith
    | succ n =>
      show min (s (n + 1)) (min (s (n + 1) - s n) (s (n + 2) - s (n + 1))) / 4 < (s (n + 1 + 1) - s (n + 1)) / 3
      have hle : min (s (n + 1)) (min (s (n + 1) - s n) (s (n + 2) - s (n + 1))) ≤ s (n + 2) - s (n + 1) := by
        calc min (s (n + 1)) (min _ _) ≤ min (s (n + 1) - s n) (s (n + 2) - s (n + 1)) := min_le_right _ _
          _ ≤ s (n + 2) - s (n + 1) := min_le_right _ _
      have hg : 0 < s (n + 2) - s (n + 1) := hgap _
      have heq : n + 1 + 1 = n + 2 := by omega
      rw [heq]
      linarith
  have hgap_prev : ∀ q m, q = m + 1 → r q < (s q - s m) / 3 := by
    intro q m hqm
    subst hqm
    show min (s (m + 1)) (min (s (m + 1) - s m) (s (m + 2) - s (m + 1))) / 4 < (s (m + 1) - s m) / 3
    have hle : min (s (m + 1)) (min (s (m + 1) - s m) (s (m + 2) - s (m + 1))) ≤ s (m + 1) - s m := by
      calc min (s (m + 1)) (min _ _) ≤ min (s (m + 1) - s m) (s (m + 2) - s (m + 1)) := min_le_right _ _
        _ ≤ s (m + 1) - s m := min_le_left _ _
    have hg : 0 < s (m + 1) - s m := hgap _
    linarith
  refine ⟨r, hrpos, hplt, ?_⟩
  intro q₁ q₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs12 : s q₁ < s q₂ := hsmono hlt
    have hdiff : 0 < s q₂ - s q₁ := sub_pos.mpr hs12
    have hle1 : q₁ + 1 ≤ q₂ := Nat.succ_le_of_lt hlt
    have hmono1 : s (q₁ + 1) ≤ s q₂ := hmono hle1
    have hgap1 : s (q₁ + 1) - s q₁ ≤ s q₂ - s q₁ := by linarith
    obtain ⟨m, rfl⟩ : ∃ m, q₂ = m + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hlt))
    have hle2 : q₁ ≤ m := Nat.le_pred_of_lt hlt
    have hmono2 : s q₁ ≤ s m := hmono hle2
    have hgap2 : s (m + 1) - s m ≤ s (m + 1) - s q₁ := by linarith
    have hr1 : r q₁ < (s (q₁ + 1) - s q₁) / 3 := hgap_le q₁
    have hr2 : r (m + 1) < (s (m + 1) - s m) / 3 := hgap_prev _ _ rfl
    have hsum : r q₁ + r (m + 1) ≤ s (m + 1) - s q₁ := by linarith
    have hdist : dist (s q₁) (s (m + 1)) = s (m + 1) - s q₁ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (hsmono hlt))]
    have hle : r q₁ + r (m + 1) ≤ dist (s q₁) (s (m + 1)) := by
      rw [hdist]
      linarith
    exact Metric.ball_disjoint_ball hle
  · have hs12 : s q₂ < s q₁ := hsmono hgt
    have hdiff : 0 < s q₁ - s q₂ := sub_pos.mpr hs12
    have hle1 : q₂ + 1 ≤ q₁ := Nat.succ_le_of_lt hgt
    have hmono1 : s (q₂ + 1) ≤ s q₁ := hmono hle1
    have hgap1 : s (q₂ + 1) - s q₂ ≤ s q₁ - s q₂ := by linarith
    obtain ⟨m, rfl⟩ : ∃ m, q₁ = m + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hgt))
    have hle2 : q₂ ≤ m := Nat.le_pred_of_lt hgt
    have hmono2 : s q₂ ≤ s m := hmono hle2
    have hgap2 : s (m + 1) - s m ≤ s (m + 1) - s q₂ := by linarith
    have hr1 : r q₂ < (s (q₂ + 1) - s q₂) / 3 := hgap_le q₂
    have hr2 : r (m + 1) < (s (m + 1) - s m) / 3 := hgap_prev _ _ rfl
    have hsum : r q₂ + r (m + 1) ≤ s (m + 1) - s q₂ := by linarith
    have hdist : dist (s (m + 1)) (s q₂) = s (m + 1) - s q₂ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hsmono hgt))]
    have hle : r (m + 1) + r q₂ ≤ dist (s (m + 1)) (s q₂) := by
      rw [hdist]
      linarith
    exact Metric.ball_disjoint_ball hle

#print axioms disjointPositiveBalls_proof

/-- Evaluation at the sole coordinate cannot bring disjoint real balls
together: `|x 0 - s| ≤ dist x (const s)`. -/
theorem space1BallsDisjoint_proof :
    Hilbert16.TerminalRecords.Space1BallsDisjointStatement := by
  intro s r hdisj q₁ q₂ hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 : dist x (fun _ : Fin 1 => s q₁) < r q₁ := Metric.mem_ball.mp hx1
  have h2 : dist x (fun _ : Fin 1 => s q₂) < r q₂ := Metric.mem_ball.mp hx2
  have e1 : |x ⟨0, by omega⟩ - s q₁| < r q₁ := by
    have hle : ‖(x - fun _ : Fin 1 => s q₁) ⟨0, by omega⟩‖ ≤ ‖x - fun _ : Fin 1 => s q₁‖ :=
      norm_le_pi_norm _ (⟨0, by omega⟩ : Fin 1)
    have heq : (x - fun _ : Fin 1 => s q₁) ⟨0, by omega⟩ = x ⟨0, by omega⟩ - s q₁ := by
      simp [Pi.sub_apply]
    rw [heq] at hle
    have hdist : dist x (fun _ : Fin 1 => s q₁) = ‖x - fun _ : Fin 1 => s q₁‖ := by
      rw [dist_eq_norm]
    rw [hdist] at h1
    simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle h1
  have e2 : |x ⟨0, by omega⟩ - s q₂| < r q₂ := by
    have hle : ‖(x - fun _ : Fin 1 => s q₂) ⟨0, by omega⟩‖ ≤ ‖x - fun _ : Fin 1 => s q₂‖ :=
      norm_le_pi_norm _ (⟨0, by omega⟩ : Fin 1)
    have heq : (x - fun _ : Fin 1 => s q₂) ⟨0, by omega⟩ = x ⟨0, by omega⟩ - s q₂ := by
      simp [Pi.sub_apply]
    rw [heq] at hle
    have hdist : dist x (fun _ : Fin 1 => s q₂) = ‖x - fun _ : Fin 1 => s q₂‖ := by
      rw [dist_eq_norm]
    rw [hdist] at h2
    simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle h2
  have hmem1 : x ⟨0, by omega⟩ ∈ Metric.ball (s q₁) (r q₁) :=
    Metric.mem_ball.mpr e1
  have hmem2 : x ⟨0, by omega⟩ ∈ Metric.ball (s q₂) (r q₂) :=
    Metric.mem_ball.mpr e2
  have hempty := Set.disjoint_left.mp (hdisj q₁ q₂ hne) hmem1 hmem2
  exact hempty.elim

#print axioms space1BallsDisjoint_proof

/-- Openness gives positive radii with balls inside the terminal domain. -/
theorem terminalDomainRadii_proof :
    Hilbert16.TerminalRecords.TerminalDomainRadiiStatement := by
  classical
  intro a n m extra S G sequence T hzero
  have hmem : ∀ q, Fin.append (sequence (T.subsequence q))
      (T.graph.branch (sequence (T.subsequence q))) ∈ T.domain :=
    Hilbert16.TerminalRecords.graphPointsInDomain_proof T hzero
  have hex : ∀ q, ∃ ε : ℝ, 0 < ε ∧
      Metric.ball (Fin.append (sequence (T.subsequence q))
        (T.graph.branch (sequence (T.subsequence q)))) ε ⊆ T.domain := by
    intro q
    exact Metric.isOpen_iff.mp T.domain_open _ (hmem q)
  choose ε hpos hsub using hex
  exact ⟨ε, hpos, hsub⟩

#print axioms terminalDomainRadii_proof

/-- Quarter-minimum with terminal radii fits affine images: `min/2` keeps
positivity and `· * L < ε` via `L / (2 * (L + 1)) < 1`. -/
theorem refinedRadii_proof :
    Hilbert16.TerminalRecords.RefinedRadiiStatement := by
  classical
  intro s r ε L hL hpos hrpos hdisj heps
  have hL1 : 0 < L + 1 := by linarith
  let ρ : ℕ → ℝ := fun q => min (r q) (ε q / (L + 1)) / 2
  have hmin_pos : ∀ q, 0 < min (r q) (ε q / (L + 1)) := by
    intro q
    exact lt_min (hrpos q) (div_pos (heps q) hL1)
  have hrpos' : ∀ q, 0 < ρ q := by
    intro q
    show 0 < min (r q) (ε q / (L + 1)) / 2
    exact div_pos (hmin_pos q) (by norm_num)
  have hle_r : ∀ q, ρ q ≤ r q := by
    intro q
    show min (r q) (ε q / (L + 1)) / 2 ≤ r q
    have h1 : min (r q) (ε q / (L + 1)) ≤ r q := min_le_left _ _
    have h2 : 0 < min (r q) (ε q / (L + 1)) := hmin_pos q
    linarith
  have hlt_eps : ∀ q, ρ q * L < ε q := by
    intro q
    show min (r q) (ε q / (L + 1)) / 2 * L < ε q
    have hle : min (r q) (ε q / (L + 1)) ≤ ε q / (L + 1) := min_le_right _ _
    have hLnonneg : 0 ≤ L := le_of_lt hL
    have hmul : min (r q) (ε q / (L + 1)) * L ≤ ε q / (L + 1) * L :=
      mul_le_mul_of_nonneg_right hle hLnonneg
    have heq : ε q / (L + 1) * L = ε q * (L / (L + 1)) := by
      field_simp
    have hfrac : L / (L + 1) < 2 := by
      have : L < 2 * (L + 1) := by linarith
      calc L / (L + 1) < 2 * (L + 1) / (L + 1) := by
            apply div_lt_div_of_pos_right this hL1
        _ = 2 := by field_simp
    have hbound : ε q / (L + 1) * L < 2 * ε q := by
      rw [heq]
      have : ε q * (L / (L + 1)) < ε q * 2 :=
        mul_lt_mul_of_pos_left hfrac (heps q)
      linarith
    linarith
  exact ⟨ρ, hrpos', hle_r, hlt_eps⟩

#print axioms refinedRadii_proof

/-- Union of disjoint positive balls stays open, disjoint and positive. -/
theorem flagDomainBalls_proof :
    Hilbert16.TerminalRecords.FlagDomainBallsStatement := by
  classical
  intro s r _hsmono _hsdiv hpos hrpos hrhalf hdisj
  have hspace_disj := Hilbert16.TerminalRecords.space1BallsDisjoint_proof s r hdisj
  let center : ℕ → Space 1 := fun q _ => s q
  have hcenter_eq : ∀ q, center q = fun _ => s q := fun q => rfl
  let U : Set (Space 1) := ⋃ q, Metric.ball (center q) (r q)
  have hopen : IsOpen U := isOpen_iUnion (fun q => Metric.isOpen_ball)
  have hsub : ∀ q, Metric.ball (center q) (r q) ⊆ U := fun q x hx =>
    Set.mem_iUnion.mpr ⟨q, hx⟩
  have hmem : ∀ q, center q ∈ U := by
    intro q
    apply hsub q
    exact Metric.mem_ball_self (hrpos q)
  have hposU : ∀ S ∈ U, 0 < S ⟨0, by omega⟩ := by
    intro S hS
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hS
    have hball : dist S (center q) < r q := Metric.mem_ball.mp hq
    have hle : ‖(S - center q) ⟨0, by omega⟩‖ ≤ ‖S - center q‖ :=
      norm_le_pi_norm _ _
    have heq : (S - center q) ⟨0, by omega⟩ = S ⟨0, by omega⟩ - s q := by
      simp [center, Pi.sub_apply]
    rw [heq] at hle
    have hdist : dist S (center q) = ‖S - center q‖ := by
      rw [dist_eq_norm]
    rw [hdist] at hball
    have habs : |S ⟨0, by omega⟩ - s q| < r q := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hball
    have hr : r q < s q / 2 := hrhalf q
    have hs : 0 < s q := hpos q
    have habs' : -(r q) < S ⟨0, by omega⟩ - s q := by
      have := abs_lt.mp habs
      exact this.1
    linarith
  exact ⟨U, hopen, center, hcenter_eq, hsub, hmem, hspace_disj, hposU⟩

#print axioms flagDomainBalls_proof

/-- Distance of an affine line from its base point factors as a product. -/
theorem affineBallImage_proof :
    Hilbert16.TerminalRecords.AffineBallImageStatement := by
  intro E _ _ c s d ρ ε hbound q x hx
  have hmem : dist x (s q) < ρ q := Metric.mem_ball.mp hx
  have hdist : dist (c q + (x - s q) • d) (c q) = |x - s q| * ‖d‖ := by
    have : c q + (x - s q) • d - c q = (x - s q) • d := by
      abel
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs]
  have hreal : dist x (s q) = |x - s q| := by
    rw [Real.dist_eq]
  rw [hreal] at hmem
  have hle : |x - s q| * ‖d‖ ≤ ρ q * ‖d‖ :=
    mul_le_mul_of_nonneg_right (le_of_lt hmem) (norm_nonneg _)
  have hlt : |x - s q| * ‖d‖ < ε q := lt_of_le_of_lt hle (hbound q)
  have hmem' : dist (c q + (x - s q) • d) (c q) < ε q := by
    rw [hdist]
    exact hlt
  exact Metric.mem_ball.mpr hmem'

#print axioms affineBallImage_proof

/-- Minimum distance to others is positive for diverging distinct points;
third fractions give disjoint balls. Main work is finiteness of close points. -/
theorem targetSeparation_proof :
    Hilbert16.TerminalRecords.TargetSeparationStatement := by
  classical
  intro E _ _ c hdiv hdistinct
  have hmin : ∀ q, ∃ d : ℝ, 0 < d ∧ ∀ q', q' ≠ q → d ≤ dist (c q) (c q') := by
    intro q
    let M := ‖c q‖ + 1
    have hev : ∀ᶠ k in atTop, M < ‖c k‖ :=
      hdiv.eventually (eventually_gt_atTop M)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let F : Finset ℕ := (Finset.range N).filter (fun q' => q' ≠ q ∧ ‖c q'‖ ≤ M)
    have hfar : ∀ q', M < ‖c q'‖ → 1 < dist (c q) (c q') := by
      intro q' hlt
      have h1 : (1 : ℝ) < ‖c q'‖ - ‖c q‖ := by linarith
      have h2 : ‖c q'‖ - ‖c q‖ ≤ ‖c q' - c q‖ := norm_sub_norm_le _ _
      have h3 : ‖c q' - c q‖ = dist (c q') (c q) := (dist_eq_norm _ _).symm
      have h4 : dist (c q') (c q) = dist (c q) (c q') := dist_comm _ _
      linarith
    by_cases hFempty : F.Nonempty
    · -- Nonempty close set: min(1, finite-min) works for close (via min'_le)
      -- and far (via ≤1 < dist from hfar).
      let D : Finset ℝ := F.image (fun q' => dist (c q) (c q'))
      have hDnonempty : D.Nonempty := hFempty.image _
      have hm0mem : D.min' hDnonempty ∈ D := Finset.min'_mem _ _
      obtain ⟨q0, hq0F, hq0eq⟩ := Finset.mem_image.mp hm0mem
      have hq0ne : q0 ≠ q := (Finset.mem_filter.mp hq0F).2.1
      have hq0pos : 0 < dist (c q) (c q0) :=
        dist_pos.mpr (hdistinct q q0 (Ne.symm hq0ne))
      have hm0pos : 0 < D.min' hDnonempty := by
        rw [← hq0eq]
        exact hq0pos
      refine ⟨min 1 (D.min' hDnonempty), lt_min zero_lt_one hm0pos, ?_⟩
      intro q' hne
      have hle1 : min 1 (D.min' hDnonempty) ≤ 1 := min_le_left _ _
      have hle2 : min 1 (D.min' hDnonempty) ≤ D.min' hDnonempty :=
        min_le_right _ _
      rcases le_or_gt (‖c q'‖) M with hleM | hltM
      · -- Close: membership + min'_le.
        have hltN : q' < N := by
          by_contra hcon
          have hge : N ≤ q' := not_lt.mp hcon
          have hgt : M < ‖c q'‖ := hN q' hge
          exact absurd hgt (not_lt.mpr hleM)
        have hmemF : q' ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN, hne, hleM⟩
        have hmemD : dist (c q) (c q') ∈ D :=
          Finset.mem_image.mpr ⟨q', hmemF, rfl⟩
        have hminle : D.min' hDnonempty ≤ dist (c q) (c q') :=
          Finset.min'_le _ _ hmemD
        linarith
      · -- Far: ≤1 < dist via hfar.
        have hdist : 1 < dist (c q) (c q') := hfar q' hltM
        linarith
    · refine ⟨1, zero_lt_one, ?_⟩
      intro q' hne
      have hMlt : M < ‖c q'‖ := by
        by_contra hcon
        have hle : ‖c q'‖ ≤ M := not_lt.mp hcon
        rcases lt_or_ge q' N with hltN | hgeN
        · have hmemF : q' ∈ F :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN, hne, hle⟩
          have : F.Nonempty := ⟨q', hmemF⟩
          exact absurd this hFempty
        · exact hcon (hN q' hgeN)
      have hdist : 1 < dist (c q) (c q') := hfar q' hMlt
      exact le_of_lt hdist
  choose d hdpos hdle using hmin
  refine ⟨fun q => d q / 3, fun q => by linarith [hdpos q], ?_⟩
  intro q₁ q₂ hne
  have hne2 : q₂ ≠ q₁ := Ne.symm hne
  have hdist_pos : 0 < dist (c q₁) (c q₂) :=
    dist_pos.mpr (hdistinct q₁ q₂ hne)
  have h1 : d q₁ ≤ dist (c q₁) (c q₂) := hdle q₁ q₂ hne2
  have h2 : d q₂ ≤ dist (c q₁) (c q₂) := by
    have h2' : d q₂ ≤ dist (c q₂) (c q₁) := hdle q₂ q₁ hne
    rwa [dist_comm] at h2'
  have hsum : d q₁ / 3 + d q₂ / 3 ≤ dist (c q₁) (c q₂) := by
    have : d q₁ / 3 + d q₂ / 3 ≤ 2 * dist (c q₁) (c q₂) / 3 := by
      linarith
    have : 2 * dist (c q₁) (c q₂) / 3 < dist (c q₁) (c q₂) := by
      linarith
    linarith
  exact Metric.ball_disjoint_ball (by linarith)

#print axioms targetSeparation_proof

/-- Subsets of disjoint sets stay disjoint. -/
theorem shrunkenDisjointBalls_proof :
    Hilbert16.TerminalRecords.ShrunkenDisjointBallsStatement := by
  intro α _ s r ρ hdisj hle q₁ q₂ hne
  have hsub1 : Metric.ball (s q₁) (ρ q₁) ⊆ Metric.ball (s q₁) (r q₁) :=
    Metric.ball_subset_ball (hle q₁)
  have hsub2 : Metric.ball (s q₂) (ρ q₂) ⊆ Metric.ball (s q₂) (r q₂) :=
    Metric.ball_subset_ball (hle q₂)
  exact Disjoint.mono hsub1 hsub2 (hdisj q₁ q₂ hne)

#print axioms shrunkenDisjointBalls_proof

/-- Disconnected coordinates combine increasing values, disjoint balls and
single-scale flag data; free domain is the disjoint union. -/
theorem disconnectedCoordinates_proof :
    Hilbert16.TerminalRecords.DisconnectedCoordinatesStatement := by
  classical
  intro N Z c hdiv
  obtain ⟨σ, hσmono, hsabsmono⟩ :=
    Hilbert16.TerminalRecords.increasingSubsequence_proof Z c hdiv
  have hdiv' : Tendsto (fun q => |(Z ∘ σ) q c|) atTop atTop :=
    hdiv.comp hσmono.tendsto_atTop
  have hsmono : StrictMono (fun q => |Z (σ q) c| + 1) :=
    hsabsmono.add_const 1
  have hsdiv : Tendsto (fun q => |Z (σ q) c| + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hdiv'
  have hspos : ∀ q, 0 < |Z (σ q) c| + 1 :=
    fun q => add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  obtain ⟨r, hrpos, hrhalf, hrdisj⟩ :=
    Hilbert16.TerminalRecords.disjointPositiveBalls_proof _ hsmono hsdiv hspos
  obtain ⟨U, hopen, center, hcenter_eq, hsub, hmem, hspacedisj, hposU⟩ :=
    Hilbert16.TerminalRecords.flagDomainBalls_proof _ _ hsmono hsdiv hspos hrpos hrhalf hrdisj
  obtain ⟨F, hall⟩ := Hilbert16.TerminalRecords.singleScaleSignature_proof
  obtain ⟨flag, hsat, hscale, hbg⟩ :=
    Hilbert16.TerminalRecords.singleScaleFlagSequence_proof F hall _ c hdiv'
  -- `s` is definitionally `|Z∘σ|+1`; `r`, `U`, `center`, `flag` already match it.
  -- Build `C` with `freeDomain = U`, reusing identity/zero formulas.
  have hC : ∃ C : RealFlagCoordinates F 0 (0 : Space 0),
      C.freeDomain = U ∧
      (∀ q, C.reference q ⟨0, by omega⟩ = |Z (σ q) c| + 1) ∧ Saturated C.flag := by
    refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _,
      U, hopen,
      id, analyticOnNhd_id, fun _ _ => 0, analyticOnNhd_const, 1, zero_lt_one,
      ?_, ?_, ?_, ?_, center, ?_, ?_, ?_, flag, hsat, ?_, ?_⟩, rfl, ?_, hsat⟩
    · intro t _
      simp
    · intro t _ S hS i
      have hpos : 0 < S ⟨0, by omega⟩ := hposU S hS
      have hi : i = Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
      rw [hi]
      show 0 < (Fin.append t S) (Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1))
      rw [Fin.append_right]
      exact hpos
    · intro t _ S _hS j
      have hfree : F.freeNode j = j := Subsingleton.elim _ _
      have hj : j = (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
      have hi : F.freeNode j = Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1) := by
        rw [hfree, hj]
        rfl
      rw [hi]
      show (Fin.append t S) (Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1)) = S j
      rw [Fin.append_right, hj]
    · intro t _ S _hS i hi
      exact absurd (hall i) hi
    · intro q
      trivial
    · intro q
      have heq : (fun j : Fin 1 => center q (Fin.natAdd 0 j)) = center q := by
        funext j
        have hj0 : j = ⟨0, by omega⟩ := Subsingleton.elim _ _
        rw [hj0]
        simp [hcenter_eq q]
      rw [heq]
      exact hmem q
    · have hlim : (fun q => (fun j : Fin 0 => center q (Fin.castAdd 1 j))) = fun _ => (0 : Space 0) := by
        funext q
        exact Subsingleton.elim _ _
      rw [hlim]
      exact tendsto_const_nhds
    · intro q
      funext i
      have hi0 : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
      rw [hi0, hscale q, hcenter_eq q]
      rfl
    · intro q
      rw [hbg q]
      rfl
    · intro q
      show center q ⟨0, by omega⟩ = |Z (σ q) c| + 1
      rw [hcenter_eq q]
  obtain ⟨C, hCfree, hCref, hCsat⟩ := hC
  refine ⟨F, 0, C, σ, hσmono, fun q => |Z (σ q) c| + 1, r, U,
    hsmono, hsdiv, hspos, fun q => rfl, hrpos, hrhalf, hrdisj,
    hopen, hCfree, ?_, hCref, hCsat⟩
  · intro q
    haveI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have heq : C.reference q = center q := by
      funext i
      have hi0 : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
      rw [hi0, hCref q, hcenter_eq q]
    rw [heq]
    exact hmem q

#print axioms disconnectedCoordinates_proof

/-- Old points with one strictly monotone divergent absolute coordinate are
distinct with diverging norms, hence admit disjoint balls. -/
theorem oldSeparation_proof :
    Hilbert16.TerminalRecords.OldSeparationStatement := by
  classical
  intro Nold O j0 σ _hσ hdiv hmono
  have hdistinct : ∀ q₁ q₂, q₁ ≠ q₂ → (O ∘ σ) q₁ ≠ (O ∘ σ) q₂ := by
    intro q₁ q₂ hne heq
    have hinj : Function.Injective (fun q => |O (σ q) j0|) := hmono.injective
    have hcongr : (fun q => |O (σ q) j0|) q₁ = (fun q => |O (σ q) j0|) q₂ := by
      have harg : (O ∘ σ) q₁ = (O ∘ σ) q₂ := heq
      have := congrArg (fun z : Space Nold => |z j0|) harg
      simpa [Function.comp] using this
    exact hne (hinj hcongr)
  have hnorm : Tendsto (fun q => ‖(O ∘ σ) q‖) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    have hev := hdiv.eventually (eventually_ge_atTop B)
    filter_upwards [hev] with q hq
    have hle : |(O (σ q)) j0| ≤ ‖(O ∘ σ) q‖ := by
      have h1 : ‖((O ∘ σ) q) j0‖ ≤ ‖(O ∘ σ) q‖ :=
        norm_le_pi_norm _ j0
      rwa [Real.norm_eq_abs] at h1
    simpa [Function.comp] using le_trans hq hle
  exact Hilbert16.TerminalRecords.targetSeparation_proof (O ∘ σ) hnorm hdistinct

#print axioms oldSeparation_proof

/-- Evaluation at the sole coordinate projects flag balls to real balls. -/
theorem space1BallTransfer_proof :
    Hilbert16.TerminalRecords.Space1BallTransferStatement := by
  intro s ρ center hcenter q x hx
  have h1 : dist x (center q) < ρ q := Metric.mem_ball.mp hx
  rw [hcenter q] at h1
  have hle : ‖(x - fun _ : Fin 1 => s q) ⟨0, by omega⟩‖ ≤
      ‖x - fun _ : Fin 1 => s q‖ :=
    norm_le_pi_norm _ (⟨0, by omega⟩ : Fin 1)
  have heq : (x - fun _ : Fin 1 => s q) ⟨0, by omega⟩ =
      x ⟨0, by omega⟩ - s q := by
    simp [Pi.sub_apply]
  rw [heq] at hle
  have hdist : dist x (fun _ : Fin 1 => s q) = ‖x - fun _ : Fin 1 => s q‖ := by
    rw [dist_eq_norm]
  rw [hdist] at h1
  have habs : |x ⟨0, by omega⟩ - s q| < ρ q := by
    simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle h1
  apply Metric.mem_ball.mpr
  rw [Real.dist_eq]
  exact habs

#print axioms space1BallTransfer_proof

/-- Two balls sharing a point have equal indices when the family is
pairwise disjoint. -/
theorem disjointBallUnique_proof :
    Hilbert16.TerminalRecords.DisjointBallUniqueStatement := by
  intro α _ c ρ hdisj x q q' h1 h2
  by_contra hne
  exact Set.disjoint_left.mp (hdisj q q' hne) h1 h2

#print axioms disjointBallUnique_proof

/-- Agreement with a continuous function on an open neighbourhood gives
continuity on the union at each covered point. -/
theorem openCoverContinuity_proof :
    Hilbert16.TerminalRecords.OpenCoverContinuityStatement := by
  intro X Y _ _ U hopen f g hcont hagree x hx
  obtain ⟨q, hxq⟩ := Set.mem_iUnion.mp hx
  have hnbhd : U q ∈ nhds x := (hopen q).mem_nhds hxq
  have hcont_at : ContinuousAt (g q) x := (hcont q).continuousAt
  have heq : (g q) =ᶠ[nhds x] f := by
    filter_upwards [hnbhd] with y hy
    exact (hagree q y hy).symm
  have hfx : f x = g q x := hagree q x hxq
  have ht : Tendsto f (nhds x) (nhds (g q x)) := Tendsto.congr' heq hcont_at
  rw [← hfx] at ht
  have hca : ContinuousAt f x := ht
  exact hca.continuousWithinAt

#print axioms openCoverContinuity_proof

/-- Greedy increasing indices with growing norms from unboundedness. -/
theorem unboundedNormSubsequence_proof :
    Hilbert16.TerminalRecords.UnboundedNormSubsequenceStatement := by
  classical
  intro Nold O hub
  have hhead : ∀ (m : ℕ), ∃ C, ∀ k, k ≤ m → ‖O k‖ ≤ C := by
    intro m
    induction m with
    | zero =>
      exact ⟨‖O 0‖, fun k hk => by
        have h0 : k = 0 := Nat.le_zero.mp hk
        rw [h0]⟩
    | succ n ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨max C ‖O (n + 1)‖, fun k hk => ?_⟩
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact le_max_right _ _
      · have hkn : k ≤ n := by omega
        exact le_trans (hC k hkn) (le_max_left _ _)
  have hex : ∀ (m : ℕ) (B : ℝ), ∃ k, m < k ∧ B < ‖O k‖ := by
    intro m B
    by_contra hcon
    push_neg at hcon
    obtain ⟨Chead, hChead⟩ := hhead m
    have htot : ∀ k, ‖O k‖ ≤ max B Chead := by
      intro k
      by_cases hk : k ≤ m
      · exact le_trans (hChead k hk) (le_max_right _ _)
      · have hmk : m < k := by omega
        exact le_trans (hcon k hmk) (le_max_left _ _)
    obtain ⟨q, hq⟩ := hub (max B Chead + 1)
    have hle := htot q
    linarith
  set next : ℕ → ℝ → ℕ := fun m B => Nat.find (hex m B) with hnext
  have hnext_gt : ∀ m B, m < next m B := fun m B => (Nat.find_spec (hex m B)).1
  have hnext_bound : ∀ m B, B < ‖O (next m B)‖ :=
    fun m B => (Nat.find_spec (hex m B)).2
  set σ : ℕ → ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ) (next 0 0)
      (fun k prev => next prev ((k : ℝ) + 1)) n with hσ
  have hσsucc : ∀ n, σ (n + 1) = next (σ n) ((n : ℝ) + 1) := fun n => rfl
  have hσlt : ∀ n, σ n < σ (n + 1) := fun n => by
    rw [hσsucc n]
    exact hnext_gt _ _
  have hσmono : StrictMono σ := strictMono_nat_of_lt_succ hσlt
  have hbound : ∀ n : ℕ, (n : ℝ) + 1 < ‖O (σ (n + 1))‖ := fun n => by
    rw [hσsucc n]
    exact hnext_bound _ _
  have hdiv : Tendsto (fun q => ‖O (σ q)‖) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    obtain ⟨Nb, hNb⟩ := exists_nat_ge B
    filter_upwards [eventually_ge_atTop (Nb + 1)] with q hq
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    have hm : Nb ≤ m := by omega
    have h1 : (m : ℝ) + 1 < ‖O (σ (m + 1))‖ := hbound m
    have h2 : (Nb : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    linarith
  exact ⟨σ, hσmono, hdiv⟩

#print axioms unboundedNormSubsequence_proof

/-- Successive maxima of diverging norms give distinct old points with
disjoint balls. -/
theorem unboundedOldSeparation_proof :
    Hilbert16.TerminalRecords.UnboundedOldSeparationStatement := by
  classical
  intro Nold O hub
  obtain ⟨τ, hτmono, hτdiv⟩ :=
    Hilbert16.TerminalRecords.unboundedNormSubsequence_proof O hub
  have hex : ∀ m, ∃ k, m < k ∧ ‖(O ∘ τ) m‖ < ‖(O ∘ τ) k‖ := by
    intro m
    have hev1 : ∀ᶠ k in atTop, m < k := eventually_gt_atTop m
    have hev2 : ∀ᶠ k in atTop, ‖(O ∘ τ) m‖ < ‖(O ∘ τ) k‖ :=
      hτdiv.eventually (eventually_gt_atTop _)
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    exact ⟨k, hk1, hk2⟩
  let next : ℕ → ℕ := fun m => Nat.find (hex m)
  have hnext_gt : ∀ m, m < next m := fun m => (Nat.find_spec (hex m)).1
  have hnext_lt : ∀ m, ‖(O ∘ τ) m‖ < ‖(O ∘ τ) (next m)‖ :=
    fun m => (Nat.find_spec (hex m)).2
  let υ : ℕ → ℕ := fun n => next^[n] 0
  have hυ_succ : ∀ n, υ (n + 1) = next (υ n) :=
    fun n => Function.iterate_succ_apply' next n 0
  have hυ_lt : ∀ n, υ n < υ (n + 1) := by
    intro n
    rw [hυ_succ n]
    exact hnext_gt (υ n)
  have hυmono : StrictMono υ := strictMono_nat_of_lt_succ hυ_lt
  have hs_lt : ∀ n, ‖(O ∘ τ) (υ n)‖ < ‖(O ∘ τ) (υ (n + 1))‖ := by
    intro n
    rw [hυ_succ n]
    exact hnext_lt (υ n)
  have hnormmono : StrictMono (fun q => ‖(O ∘ τ) (υ q)‖) :=
    strictMono_nat_of_lt_succ hs_lt
  refine ⟨τ ∘ υ, fun i k hik => hτmono (hυmono hik), ?_⟩
  have hdiv : Tendsto (fun q => ‖O ((τ ∘ υ) q)‖) atTop atTop :=
    hτdiv.comp hυmono.tendsto_atTop
  have hmono : StrictMono (fun q => ‖O ((τ ∘ υ) q)‖) := hnormmono
  have hdistinct : ∀ q₁ q₂, q₁ ≠ q₂ → (O ∘ (τ ∘ υ)) q₁ ≠ (O ∘ (τ ∘ υ)) q₂ := by
    intro q₁ q₂ hne heq
    have hinj : Function.Injective (fun q => ‖O ((τ ∘ υ) q)‖) := hmono.injective
    have hcongr : (fun q => ‖O ((τ ∘ υ) q)‖) q₁ =
        (fun q => ‖O ((τ ∘ υ) q)‖) q₂ := by
      have harg : (O ∘ (τ ∘ υ)) q₁ = (O ∘ (τ ∘ υ)) q₂ := heq
      have := congrArg (fun z : Space Nold => ‖z‖) harg
      simpa [Function.comp] using this
    exact hne (hinj hcongr)
  exact Hilbert16.TerminalRecords.targetSeparation_proof (O ∘ (τ ∘ υ)) hdiv hdistinct

#print axioms unboundedOldSeparation_proof

/-- Old-divergent total-zero graphs compile to flag data: the shared
subsequence gives flag balls, terminal radii and old separation; affine
maps shift along the constant-one diagonal with linear recovery. -/
theorem conditionalOldDivergent_proof :
    Hilbert16.TerminalRecords.ConditionalOldDivergentStatement := by
  classical
  intro a n m extra S G sequence T hzero j0 hc
  set Z : ℕ → Space ((a + n + extra) + T.added) := fun q =>
    Fin.append (sequence (T.subsequence q))
      (T.graph.branch (sequence (T.subsequence q))) with hZ
  set O : ℕ → Space (a + n + extra) := fun q =>
    sequence (T.subsequence q) with hO
  have hZO : ∀ q, Z q T.coordinate = O q j0 := by
    intro q
    simp only [hZ, hO, hc, Fin.append_left]
  have hdivZ : Tendsto (fun q => |Z q T.coordinate|) atTop atTop := T.diverges
  have hdivOld : Tendsto (fun q => |O q j0|) atTop atTop := by
    simpa [hZO] using hdivZ
  obtain ⟨σ, hσmono, habsmonoO⟩ :=
    Hilbert16.TerminalRecords.increasingSubsequence_proof O j0 hdivOld
  have hdivO' : Tendsto (fun q => |O (σ q) j0|) atTop atTop :=
    hdivOld.comp hσmono.tendsto_atTop
  set s : ℕ → ℝ := fun q => |O (σ q) j0| + 1 with hs
  have hsmono : StrictMono s := habsmonoO.add_const 1
  have hsdiv : Tendsto s atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hdivO'
  have hspos : ∀ q, 0 < s q := fun q =>
    add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  obtain ⟨r, hrpos, hrhalf, hrdisj⟩ :=
    Hilbert16.TerminalRecords.disjointPositiveBalls_proof s hsmono hsdiv hspos
  obtain ⟨δold, hδpos, hδdisj⟩ :=
    Hilbert16.TerminalRecords.oldSeparation_proof O j0 σ hσmono hdivO' habsmonoO
  obtain ⟨ε, hεpos, hεsub⟩ :=
    Hilbert16.TerminalRecords.terminalDomainRadii_proof T hzero
  set εσ : ℕ → ℝ := fun q => ε (σ q) with hεσ
  set Gq : ℕ → Space ((a + n + extra) + T.added) := Z ∘ σ with hGq
  set Oσ : ℕ → Space (a + n + extra) := O ∘ σ with hOσ
  have hεsub' : ∀ q, Metric.ball (Gq q) (εσ q) ⊆ T.domain := by
    intro q
    simpa [hGq, hεσ] using hεsub (σ q)
  set d : Space ((a + n + extra) + T.added) := fun _ => 1 with hd
  set dOld : Space (a + n + extra) := fun _ => 1 with hdOld
  set L : ℝ := ‖d‖ + ‖dOld‖ + 1 with hL
  have hLpos : 0 < L := by
    have h1 := norm_nonneg d
    have h2 := norm_nonneg dOld
    linarith
  have hLd : ‖d‖ ≤ L := by
    have h2 := norm_nonneg dOld
    simp only [hL]
    linarith
  have hLo : ‖dOld‖ ≤ L := by
    have h1 := norm_nonneg d
    simp only [hL]
    linarith
  set εc : ℕ → ℝ := fun q => min (εσ q) (δold q) with hεc
  have hεcpos : ∀ q, 0 < εc q := by
    intro q
    have h1 : 0 < εσ q := hεpos (σ q)
    have h2 : 0 < δold q := hδpos q
    simpa [hεc] using lt_min h1 h2
  obtain ⟨ρ, hρpos, hρle, hρlt⟩ :=
    Hilbert16.TerminalRecords.refinedRadii_proof s r εc L hLpos hspos hrpos hrdisj hεcpos
  have hρε : ∀ q, ρ q * ‖d‖ < εσ q := by
    intro q
    have h1 : ρ q * L < εc q := hρlt q
    have h2 : εc q ≤ εσ q := by simpa [hεc] using min_le_left _ _
    have h3 : ρ q * ‖d‖ ≤ ρ q * L :=
      mul_le_mul_of_nonneg_left hLd (le_of_lt (hρpos q))
    exact lt_of_le_of_lt h3 (lt_of_lt_of_le h1 h2)
  have hρδ : ∀ q, ρ q * ‖dOld‖ < δold q := by
    intro q
    have h1 : ρ q * L < εc q := hρlt q
    have h2 : εc q ≤ δold q := by simpa [hεc] using min_le_right _ _
    have h3 : ρ q * ‖dOld‖ ≤ ρ q * L :=
      mul_le_mul_of_nonneg_left hLo (le_of_lt (hρpos q))
    exact lt_of_le_of_lt h3 (lt_of_lt_of_le h1 h2)
  have hρhalf : ∀ q, ρ q < s q / 2 := by
    intro q
    have h1 : ρ q ≤ r q := hρle q
    have h2 : r q < s q / 2 := hrhalf q
    linarith
  have hρdisjR : ∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.ball (s q₁) (ρ q₁)) (Metric.ball (s q₂) (ρ q₂)) :=
    Hilbert16.TerminalRecords.shrunkenDisjointBalls_proof s r ρ hrdisj hρle
  set center : ℕ → Space 1 := fun q _ => s q with hcenter
  set U' : Set (Space 1) := ⋃ q, Metric.ball (center q) (ρ q) with hU'
  have hopen' : IsOpen U' := isOpen_iUnion fun q => Metric.isOpen_ball
  have hcenter_eq : ∀ q, center q = fun _ => s q := fun q => rfl
  have hU'mem : ∀ S ∈ U', ∃ q, S ∈ Metric.ball (center q) (ρ q) := by
    intro S hS
    rw [hU'] at hS
    exact Set.mem_iUnion.mp hS
  have hsub' : ∀ q, Metric.ball (center q) (ρ q) ⊆ U' := by
    intro q x hx
    rw [hU']
    exact Set.mem_iUnion.mpr ⟨q, hx⟩
  have hmem' : ∀ q, center q ∈ U' :=
    fun q => hsub' q (Metric.mem_ball_self (hρpos q))
  have hspacedisj' : ∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.ball (center q₁) (ρ q₁))
        (Metric.ball (center q₂) (ρ q₂)) := by
    intro q₁ q₂ hne
    have h := Hilbert16.TerminalRecords.space1BallsDisjoint_proof s ρ hρdisjR q₁ q₂ hne
    simpa [hcenter_eq] using h
  have hposU' : ∀ S ∈ U', 0 < S ⟨0, by omega⟩ := by
    intro S hS
    obtain ⟨q, hq⟩ := hU'mem S hS
    have hball : dist S (center q) < ρ q := Metric.mem_ball.mp hq
    have hle : ‖(S - center q) ⟨0, by omega⟩‖ ≤ ‖S - center q‖ :=
      norm_le_pi_norm _ _
    have heq : (S - center q) ⟨0, by omega⟩ = S ⟨0, by omega⟩ - s q := by
      simp [hcenter, Pi.sub_apply]
    rw [heq] at hle
    have hdist : dist S (center q) = ‖S - center q‖ := by
      rw [dist_eq_norm]
    rw [hdist] at hball
    have habs : |S ⟨0, by omega⟩ - s q| < ρ q := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hball
    have hr : ρ q < s q / 2 := hρhalf q
    have hs0 : 0 < s q := hspos q
    have habs' : -(ρ q) < S ⟨0, by omega⟩ - s q := by
      have := abs_lt.mp habs
      exact this.1
    linarith
  obtain ⟨F, hall⟩ := Hilbert16.TerminalRecords.singleScaleSignature_proof
  obtain ⟨flag, hsat, hscale, hbg⟩ :=
    Hilbert16.TerminalRecords.singleScaleFlagSequence_proof F hall (O ∘ σ) j0 hdivO'
  have hscale' : ∀ q, flag.scale q ⟨0, by omega⟩ = s q := by
    intro q
    have h := hscale q
    simpa [hs, Function.comp] using h
  obtain ⟨C, hCOrd, hCfree, hCrefFun, hCsat⟩ :
      ∃ C : RealFlagCoordinates F 0 (0 : Space 0),
        C.ordinaryDomain = Set.univ ∧ C.freeDomain = U' ∧
        C.reference = center ∧ Saturated C.flag := by
    refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, U', hopen',
      id, analyticOnNhd_id, fun _ _ => 0, analyticOnNhd_const, 1, zero_lt_one,
      ?_, ?_, ?_, ?_, center, ?_, ?_, ?_, flag, hsat, ?_, ?_⟩,
      rfl, rfl, rfl, hsat⟩
    · intro t _
      simp
    · intro t _ S hS i
      have hpos : 0 < S ⟨0, by omega⟩ := hposU' S hS
      have hi : i = Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
      rw [hi]
      show 0 < (Fin.append t S) (Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1))
      rw [Fin.append_right]
      exact hpos
    · intro t _ S _hS j
      have hfree : F.freeNode j = j := Subsingleton.elim _ _
      have hj : j = (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
      have hi : F.freeNode j = Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1) := by
        rw [hfree, hj]
        rfl
      rw [hi]
      show (Fin.append t S) (Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1)) = S j
      rw [Fin.append_right, hj]
    · intro t _ S _hS i hi
      exact absurd (hall i) hi
    · intro q
      trivial
    · intro q
      have heq : (fun j : Fin 1 => center q (Fin.natAdd 0 j)) = center q := by
        funext j
        have hj0 : j = ⟨0, by omega⟩ := Subsingleton.elim _ _
        rw [hj0]
      rw [heq]
      exact hmem' q
    · have hlim : (fun q => (fun j : Fin 0 => center q (Fin.castAdd 1 j))) = fun _ => (0 : Space 0) := by
        funext q
        exact Subsingleton.elim _ _
      rw [hlim]
      exact tendsto_const_nhds
    · intro q
      funext i
      have hi0 : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
      rw [hi0, hscale' q, hcenter_eq q]
      rfl
    · intro q
      rw [hbg q]
      rfl
  -- Chosen flag-ball index
  set qOf : Space 1 → ℕ := fun S =>
    if h : ∃ q, S ∈ Metric.ball (center q) (ρ q) then Classical.choose h else 0 with hqOf
  have hqOf_spec : ∀ (S : Space 1) (q : ℕ),
      S ∈ Metric.ball (center q) (ρ q) → qOf S = q := by
    intro S q hmem
    have hex : ∃ q', S ∈ Metric.ball (center q') (ρ q') := ⟨q, hmem⟩
    have hch : qOf S = Classical.choose hex := by
      simp only [hqOf]
      exact dite_eq_left hex
    have hspec : S ∈ Metric.ball (center (Classical.choose hex))
      (ρ (Classical.choose hex)) := Classical.choose_spec hex
    have hun := Hilbert16.TerminalRecords.disjointBallUnique_proof center ρ
      hspacedisj' S _ _ hspec hmem
    rw [hch]
    exact hun
  -- Affine pieces and chosen map on the flag domain
  set g : ℕ → Space 1 → Space ((a + n + extra) + T.added) := fun q S =>
    Gq q + ((S ⟨0, by omega⟩ - s q) • d) with hg
  set map' : Space 1 → Space ((a + n + extra) + T.added) := fun S =>
    Gq (qOf S) + ((S ⟨0, by omega⟩ - s (qOf S)) • d) with hmap'
  have hgcont : ∀ q, Continuous (g q) := by
    intro q
    have heval : Continuous (fun S : Space 1 => S ⟨0, by omega⟩) :=
      continuous_apply _
    have hsub : Continuous (fun S : Space 1 => S ⟨0, by omega⟩ - s q) :=
      heval.sub continuous_const
    have hsmul : Continuous (fun S : Space 1 => ((S ⟨0, by omega⟩ - s q) • d)) :=
      hsub.smul continuous_const
    have hadd : Continuous (fun S : Space 1 => Gq q + ((S ⟨0, by omega⟩ - s q) • d)) :=
      continuous_const.add hsmul
    simpa [hg] using hadd
  have hagree : ∀ q (S : Space 1), S ∈ Metric.ball (center q) (ρ q) →
      map' S = g q S := by
    intro q S hmem
    have hq : qOf S = q := hqOf_spec S q hmem
    simp only [hmap', hg]
    rw [hq]
  have hcontU : ContinuousOn map' U' := by
    rw [hU']
    exact Hilbert16.TerminalRecords.openCoverContinuity_proof
      _ (fun q => Metric.isOpen_ball) _ _ hgcont hagree
  -- Lift through the free projection
  set freePart : Space (0 + 1) → Space 1 := fun x j => x (Fin.natAdd 0 j) with hfreePart
  have hfreeCont : Continuous freePart :=
    continuous_pi fun j => continuous_apply _
  have hdom : ∀ x : Space (0 + 1), x ∈ C.domain ↔ freePart x ∈ U' := by
    intro x
    simp only [RealFlagCoordinates.domain, hCOrd, hCfree, hfreePart,
      Set.mem_setOf_eq, Set.mem_univ, true_and]
  set mmap : Space (0 + 1) → Space ((a + n + extra) + T.added) :=
    map' ∘ freePart with hmmap
  have hmapsTo : Set.MapsTo freePart C.domain U' := fun x hx => (hdom x).mp hx
  have hmapCont : ContinuousOn mmap C.domain := by
    rw [hmmap]
    exact hcontU.comp hfreeCont.continuousOn hmapsTo
  have href : ∀ q, freePart (C.reference q) = center q := by
    intro q
    rw [hCrefFun]
  have hhit : ∀ q, mmap (C.reference q) =
      Fin.append (sequence (T.subsequence (σ q)))
        (T.graph.branch (sequence (T.subsequence (σ q)))) := by
    intro q
    have hS : freePart (C.reference q) = center q := href q
    have hmem : freePart (C.reference q) ∈ Metric.ball (center q) (ρ q) := by
      rw [hS]
      exact Metric.mem_ball_self (hρpos q)
    have hq : qOf (freePart (C.reference q)) = q := hqOf_spec _ q hmem
    have hval : (freePart (C.reference q)) ⟨0, by omega⟩ = s q := by
      rw [hS, hcenter_eq q]
    have hmap : map' (freePart (C.reference q)) =
        Gq q + (((freePart (C.reference q)) ⟨0, by omega⟩ - s q) • d) := by
      have := hagree q _ hmem
      simpa [hg] using this
    rw [hmmap]
    show map' (freePart (C.reference q)) = _
    rw [hmap, hval]
    simp only [sub_self, zero_smul, add_zero, hGq, hZ, Function.comp]
  have htarget : ∀ x ∈ C.domain, mmap x ∈ T.domain := by
    intro x hx
    have hS : freePart x ∈ U' := (hdom x).mp hx
    obtain ⟨q, hqmem⟩ := hU'mem _ hS
    have hq : qOf (freePart x) = q := hqOf_spec _ q hqmem
    have hx0 : (freePart x) ⟨0, by omega⟩ ∈ Metric.ball (s q) (ρ q) :=
      Hilbert16.TerminalRecords.space1BallTransfer_proof s ρ center
        hcenter_eq q _ hqmem
    have himg : Gq q + (((freePart x) ⟨0, by omega⟩ - s q) • d) ∈
        Metric.ball (Gq q) (εσ q) :=
      Hilbert16.TerminalRecords.affineBallImage_proof Gq s d ρ εσ hρε q _ hx0
    have hmap : mmap x = Gq q + (((freePart x) ⟨0, by omega⟩ - s q) • d) := by
      rw [hmmap]
      show map' (freePart x) = _
      have := hagree q _ hqmem
      simpa [hg, hq] using this
    rw [hmap]
    exact hεsub' q himg
  -- Recovery from old projections
  have hδdisj' : ∀ q₁ q₂, q₁ ≠ q₂ →
      Disjoint (Metric.ball (Oσ q₁) (δold q₁))
        (Metric.ball (Oσ q₂) (δold q₂)) := hδdisj
  set rOf : Space (a + n + extra) → ℕ := fun z =>
    if h : ∃ q, z ∈ Metric.ball (Oσ q) (δold q) then Classical.choose h else 0 with hrOf
  have hrOf_spec : ∀ (z : Space (a + n + extra)) (q : ℕ),
      z ∈ Metric.ball (Oσ q) (δold q) → rOf z = q := by
    intro z q hmem
    have hex : ∃ q', z ∈ Metric.ball (Oσ q') (δold q') := ⟨q, hmem⟩
    have hch : rOf z = Classical.choose hex := by
      simp only [hrOf]
      exact dite_eq_left hex
    have hspec : z ∈ Metric.ball (Oσ (Classical.choose hex))
      (δold (Classical.choose hex)) := Classical.choose_spec hex
    have hun := Hilbert16.TerminalRecords.disjointBallUnique_proof Oσ δold
      hδdisj' z _ _ hspec hmem
    rw [hch]
    exact hun
  set recover : Space (a + n + extra) → ℝ := fun z =>
    (z j0 - Oσ (rOf z) j0) + s (rOf z) with hrecover
  have hdOld0 : dOld j0 = 1 := rfl
  have hold_eq : ∀ (x : Space (0 + 1)) (q : ℕ),
      freePart x ∈ Metric.ball (center q) (ρ q) →
      (fun j => mmap x (Fin.castAdd T.added j)) =
        Oσ q + (((freePart x) ⟨0, by omega⟩ - s q) • dOld) := by
    intro x q hmem
    have hq : qOf (freePart x) = q := hqOf_spec _ q hmem
    have hmap : mmap x = Gq q + (((freePart x) ⟨0, by omega⟩ - s q) • d) := by
      rw [hmmap]
      show map' (freePart x) = _
      have := hagree q _ hmem
      simpa [hg, hq] using this
    funext j
    rw [hmap]
    simp only [Pi.add_apply, Pi.smul_apply]
    have eG : Gq q (Fin.castAdd T.added j) = Oσ q j := by
      simp only [hGq, hZ, hOσ, hO, Function.comp, Fin.append_left]
    have ed : d (Fin.castAdd T.added j) = dOld j := rfl
    rw [eG, ed]
  have hfree : ∀ x ∈ C.domain,
      recover (fun j => mmap x (Fin.castAdd T.added j)) =
        x (Fin.natAdd 0 ⟨0, by omega⟩) := by
    intro x hx
    have hS : freePart x ∈ U' := (hdom x).mp hx
    obtain ⟨q, hqmem⟩ := hU'mem _ hS
    have hx0 : (freePart x) ⟨0, by omega⟩ ∈ Metric.ball (s q) (ρ q) :=
      Hilbert16.TerminalRecords.space1BallTransfer_proof s ρ center
        hcenter_eq q _ hqmem
    have heq := hold_eq x q hqmem
    have hmem_old : (fun j => mmap x (Fin.castAdd T.added j)) ∈
        Metric.ball (Oσ q) (δold q) := by
      rw [heq]
      exact Hilbert16.TerminalRecords.affineBallImage_proof Oσ s dOld ρ δold
        hρδ q _ hx0
    have hr : rOf (fun j => mmap x (Fin.castAdd T.added j)) = q :=
      hrOf_spec _ q hmem_old
    have hrec : recover (fun j => mmap x (Fin.castAdd T.added j)) =
        (((fun j => mmap x (Fin.castAdd T.added j)) j0 - Oσ q j0) + s q) := by
      simp only [hrecover]
      rw [hr]
    rw [hrec, heq]
    simp only [Pi.add_apply, Pi.smul_apply, hdOld0, smul_eq_mul, mul_one]
    have hSx : x (Fin.natAdd 0 ⟨0, by omega⟩) = (freePart x) ⟨0, by omega⟩ := rfl
    rw [hSx]
    ring
  refine ⟨1, 1, 0, F, 0, C, mmap, hmapCont, σ, hσmono, hhit, htarget,
    ⟨0, by omega⟩, recover, ?_⟩
  intro x hx
  exact hfree x hx

#print axioms conditionalOldDivergent_proof

/-- Closed balls in finite dimension are compact, so bounded sequences
have convergent subsequences. -/
theorem boundedConvergentSubsequence_proof :
    Hilbert16.TerminalRecords.BoundedConvergentSubsequenceStatement := by
  classical
  intro Nold O hB
  obtain ⟨B, hB⟩ := hB
  obtain ⟨L, -, τ, hτ, hL⟩ := IsCompact.tendsto_subseq
    (isCompact_closedBall (0 : Space Nold) B)
    (fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hB n)
  exact ⟨τ, hτ, L, hL⟩

#print axioms boundedConvergentSubsequence_proof

/-- Shift past the single possible occurrence of the limit. -/
theorem avoidLimitSubsequence_proof :
    Hilbert16.TerminalRecords.AvoidLimitSubsequenceStatement := by
  classical
  intro N Y L hinj
  by_cases hex : ∃ q₀, Y q₀ = L
  · obtain ⟨q₀, hq₀⟩ := hex
    set τ : ℕ → ℕ := fun q => q₀ + 1 + q with hτ
    have hτmono : StrictMono τ := by
      intro a b hab
      show q₀ + 1 + a < q₀ + 1 + b
      omega
    refine ⟨τ, hτmono, fun q hcon => ?_⟩
    have key : Y (τ q) = Y q₀ := by rw [hcon, hq₀]
    have heq2 : τ q = q₀ := hinj key
    have hexpand : τ q = q₀ + 1 + q := rfl
    omega
  · exact ⟨id, strictMono_id, fun q hcon => hex ⟨q, hcon⟩⟩

#print axioms avoidLimitSubsequence_proof

/-- Minimum distance to others is positive for convergent distinct points
avoiding the limit; third fractions give disjoint balls. -/
theorem convergentSeparation_proof :
    Hilbert16.TerminalRecords.ConvergentSeparationStatement := by
  classical
  intro N c L hL havoid hdistinct
  have hmin : ∀ q, ∃ d : ℝ, 0 < d ∧ ∀ q', q' ≠ q → d ≤ dist (c q) (c q') := by
    intro q
    have he : 0 < dist (c q) L := dist_pos.mpr (havoid q)
    have hev : ∀ᶠ k in atTop, dist (c k) L < dist (c q) L / 2 :=
      hL.eventually (Metric.ball_mem_nhds L (half_pos he))
    obtain ⟨Nn, hNn⟩ := eventually_atTop.mp hev
    let F : Finset ℕ := (Finset.range Nn).filter (fun q' => q' ≠ q)
    have htail : ∀ q', Nn ≤ q' → dist (c q) L / 2 ≤ dist (c q) (c q') := by
      intro q' hge
      have h2 : dist (c q') L < dist (c q) L / 2 := hNn q' hge
      have htri : dist (c q) L ≤ dist (c q) (c q') + dist (c q') L :=
        dist_triangle _ _ _
      linarith
    by_cases hFempty : F.Nonempty
    · let D : Finset ℝ := F.image (fun q' => dist (c q) (c q'))
      have hDnonempty : D.Nonempty := hFempty.image _
      have hm0mem : D.min' hDnonempty ∈ D := Finset.min'_mem _ _
      obtain ⟨q0, hq0F, hq0eq⟩ := Finset.mem_image.mp hm0mem
      have hq0ne : q0 ≠ q := (Finset.mem_filter.mp hq0F).2
      have hq0pos : 0 < dist (c q) (c q0) :=
        dist_pos.mpr (hdistinct q q0 (Ne.symm hq0ne))
      have hm0pos : 0 < D.min' hDnonempty := by
        rw [← hq0eq]
        exact hq0pos
      refine ⟨min (dist (c q) L / 2) (D.min' hDnonempty),
        lt_min (half_pos he) hm0pos, ?_⟩
      intro q' hne
      have hle2 : min (dist (c q) L / 2) (D.min' hDnonempty) ≤ D.min' hDnonempty :=
        min_le_right _ _
      rcases lt_or_ge q' Nn with hltN | hgeN
      · have hmemF : q' ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN, hne⟩
        have hmemD : dist (c q) (c q') ∈ D :=
          Finset.mem_image.mpr ⟨q', hmemF, rfl⟩
        have hminle : D.min' hDnonempty ≤ dist (c q) (c q') :=
          Finset.min'_le _ _ hmemD
        linarith
      · have hle1 : min (dist (c q) L / 2) (D.min' hDnonempty) ≤
            dist (c q) L / 2 := min_le_left _ _
        have htail' := htail q' hgeN
        linarith
    · refine ⟨dist (c q) L / 2, half_pos he, ?_⟩
      intro q' hne
      have hgeN : Nn ≤ q' := by
        by_contra hcon
        have hlt : q' < Nn := not_le.mp hcon
        have hmemF : q' ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne⟩
        exact hFempty ⟨q', hmemF⟩
      exact htail q' hgeN
  choose d hdpos hdle using hmin
  refine ⟨fun q => d q / 3, fun q => by linarith [hdpos q], ?_⟩
  intro q₁ q₂ hne
  have hne2 : q₂ ≠ q₁ := Ne.symm hne
  have hdist_pos : 0 < dist (c q₁) (c q₂) :=
    dist_pos.mpr (hdistinct q₁ q₂ hne)
  have h1 : d q₁ ≤ dist (c q₁) (c q₂) := hdle q₁ q₂ hne2
  have h2 : d q₂ ≤ dist (c q₁) (c q₂) := by
    have h2' : d q₂ ≤ dist (c q₂) (c q₁) := hdle q₂ q₁ hne
    rwa [dist_comm] at h2'
  have hsum : d q₁ / 3 + d q₂ / 3 ≤ dist (c q₁) (c q₂) := by
    have : d q₁ / 3 + d q₂ / 3 ≤ 2 * dist (c q₁) (c q₂) / 3 := by
      linarith
    have : 2 * dist (c q₁) (c q₂) / 3 < dist (c q₁) (c q₂) := by
      linarith
    linarith
  exact Metric.ball_disjoint_ball (by linarith)

#print axioms convergentSeparation_proof

/-- Avoid the limit, keep convergence and distinctness, then separate. -/
theorem branchBoundedRoute_proof :
    Hilbert16.TerminalRecords.BranchBoundedRouteStatement := by
  classical
  intro Nold O L τc hτc hconv hinj
  obtain ⟨τa, hτamono, havoid⟩ :=
    Hilbert16.TerminalRecords.avoidLimitSubsequence_proof (O ∘ τc) L hinj
  have hinj' : Function.Injective ((O ∘ τc) ∘ τa) :=
    hinj.comp hτamono.injective
  have hdist' : ∀ q₁ q₂, q₁ ≠ q₂ → ((O ∘ τc) ∘ τa) q₁ ≠ ((O ∘ τc) ∘ τa) q₂ :=
    fun q₁ q₂ hne heq => hne (hinj' heq)
  obtain ⟨δ, hδpos, hδdisj⟩ :=
    Hilbert16.TerminalRecords.convergentSeparation_proof ((O ∘ τc) ∘ τa) L
      (hconv.comp hτamono.tendsto_atTop) (fun q => havoid q) hdist'
  exact ⟨τc ∘ τa, fun i k hik => hτc (hτamono hik), δ, hδpos, hδdisj⟩

#print axioms branchBoundedRoute_proof

/-- Branch-divergent total-zero graphs compile to flag data: the flag
follows full divergence while old projections separate along the shared
subsequence (unbounded norms or convergent injective avoidance). -/
theorem conditionalBranchDivergent_proof :
    Hilbert16.TerminalRecords.ConditionalBranchDivergentStatement := by
  classical
  intro a n m extra S G sequence T hzero j1 hc
  set Z : ℕ → Space ((a + n + extra) + T.added) := fun q =>
    Fin.append (sequence (T.subsequence q))
      (T.graph.branch (sequence (T.subsequence q))) with hZ
  set O : ℕ → Space (a + n + extra) := fun q =>
    sequence (T.subsequence q) with hO
  rcases Nat.eq_zero_or_pos (a + n + extra) with hN | hNpos
  · have hconst : ∀ q, Z q = Z 0 := by
      intro q
      have e1 : sequence (T.subsequence q) = sequence (T.subsequence 0) := by
        funext i
        have hlt := i.isLt
        have hfalse : False := by omega
        exact hfalse.elim
      simp only [hZ]
      rw [e1]
    have hfalse : False := by
      have hev := T.diverges.eventually
        (eventually_ge_atTop (|Z 0 T.coordinate| + 1))
      obtain ⟨q, hq⟩ := hev.exists
      have hqZ : |Z 0 T.coordinate| + 1 ≤ |Z q T.coordinate| := hq
      rw [hconst q] at hqZ
      linarith
    exact hfalse.elim
  · set j0' : Fin (a + n + extra) := ⟨0, hNpos⟩ with hj0'
    obtain ⟨σf, hσfmono, habsmonoF⟩ :=
      Hilbert16.TerminalRecords.increasingSubsequence_proof Z T.coordinate T.diverges
    have hdivF' : Tendsto (fun q => |Z (σf q) T.coordinate|) atTop atTop :=
      T.diverges.comp hσfmono.tendsto_atTop
    obtain ⟨σ, hσmono, habsmonoτ, hdivτ', δold, hδpos, hδdisj⟩ :
        ∃ (σ : ℕ → ℕ) (_ : StrictMono σ),
          StrictMono (fun q => |Z (σ q) T.coordinate|) ∧
          Tendsto (fun q => |Z (σ q) T.coordinate|) atTop atTop ∧
          ∃ (δold : ℕ → ℝ), (∀ q, 0 < δold q) ∧
            ∀ q₁ q₂, q₁ ≠ q₂ →
              Disjoint (Metric.ball ((O ∘ σ) q₁) (δold q₁))
                (Metric.ball ((O ∘ σ) q₂) (δold q₂)) := by
      by_cases hbdd : ∃ B, ∀ q, ‖(O ∘ σf) q‖ ≤ B
      · obtain ⟨τc, hτcmono, L, hLconv⟩ :=
          Hilbert16.TerminalRecords.boundedConvergentSubsequence_proof (O ∘ σf) hbdd
        have hOinj : Function.Injective (O ∘ σf) := by
          intro a1 b1 hab
          have eS : sequence (T.subsequence (σf a1)) =
              sequence (T.subsequence (σf b1)) := hab
          have eZ : Z (σf a1) = Z (σf b1) := by
            simp only [hZ]
            rw [eS]
          have eabs : (fun q => |Z (σf q) T.coordinate|) a1 =
              (fun q => |Z (σf q) T.coordinate|) b1 := by
            have h := congrArg
              (fun z : Space ((a + n + extra) + T.added) => |z T.coordinate|) eZ
            simpa using h
          exact habsmonoF.injective eabs
        have hOinjC : Function.Injective ((O ∘ σf) ∘ τc) :=
          hOinj.comp hτcmono.injective
        obtain ⟨τa, hτamono, havoid⟩ :=
          Hilbert16.TerminalRecords.avoidLimitSubsequence_proof ((O ∘ σf) ∘ τc) L hOinjC
        have hconvA : Tendsto (((O ∘ σf) ∘ τc) ∘ τa) atTop (𝓝 L) :=
          hLconv.comp hτamono.tendsto_atTop
        have hinjA : Function.Injective (((O ∘ σf) ∘ τc) ∘ τa) :=
          hOinjC.comp hτamono.injective
        have hdistA : ∀ q₁ q₂, q₁ ≠ q₂ → (((O ∘ σf) ∘ τc) ∘ τa) q₁ ≠
            (((O ∘ σf) ∘ τc) ∘ τa) q₂ :=
          fun q₁ q₂ hne heq => hne (hinjA heq)
        obtain ⟨δold, hδpos, hδdisj⟩ :=
          Hilbert16.TerminalRecords.convergentSeparation_proof
            (((O ∘ σf) ∘ τc) ∘ τa) L hconvA (fun q => havoid q) hdistA
        have hrestmono : StrictMono (τc ∘ τa) :=
          fun i k hik => hτcmono (hτamono hik)
        exact ⟨σf ∘ τc ∘ τa, fun i k hik => hσfmono (hτcmono (hτamono hik)),
          habsmonoF.comp hrestmono,
          hdivF'.comp hrestmono.tendsto_atTop,
          δold, hδpos, hδdisj⟩
      · have hub' : ∀ B : ℝ, ∃ q, B ≤ ‖(O ∘ σf) q‖ := by
          intro B
          by_contra hcon
          have hle : ∀ q, ‖(O ∘ σf) q‖ ≤ B :=
            fun q => le_of_lt (lt_of_not_ge (fun h => hcon ⟨q, h⟩))
          exact hbdd ⟨B, hle⟩
        obtain ⟨σo, hσomono, δold, hδpos, hδdisj⟩ :=
          Hilbert16.TerminalRecords.unboundedOldSeparation_proof (O ∘ σf) hub'
        exact ⟨σf ∘ σo, fun i k hik => hσfmono (hσomono hik),
          habsmonoF.comp hσomono, hdivF'.comp hσomono.tendsto_atTop,
          δold, hδpos, hδdisj⟩
    set s : ℕ → ℝ := fun q => |Z (σ q) T.coordinate| + 1 with hs
    have hsmono : StrictMono s := habsmonoτ.add_const 1
    have hsdiv : Tendsto s atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 hdivτ'
    have hspos : ∀ q, 0 < s q := fun q =>
      add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    obtain ⟨r, hrpos, hrhalf, hrdisj⟩ :=
      Hilbert16.TerminalRecords.disjointPositiveBalls_proof s hsmono hsdiv hspos
    obtain ⟨ε, hεpos, hεsub⟩ :=
      Hilbert16.TerminalRecords.terminalDomainRadii_proof T hzero
    set εσ : ℕ → ℝ := fun q => ε (σ q) with hεσ
    set Gq : ℕ → Space ((a + n + extra) + T.added) := Z ∘ σ with hGq
    set Oσ : ℕ → Space (a + n + extra) := O ∘ σ with hOσ
    have hεsub' : ∀ q, Metric.ball (Gq q) (εσ q) ⊆ T.domain := by
      intro q
      simpa [hGq, hεσ] using hεsub (σ q)
    set d : Space ((a + n + extra) + T.added) := fun _ => 1 with hd
    set dOld : Space (a + n + extra) := fun _ => 1 with hdOld
    set L : ℝ := ‖d‖ + ‖dOld‖ + 1 with hL
    have hLpos : 0 < L := by
      have h1 := norm_nonneg d
      have h2 := norm_nonneg dOld
      linarith
    have hLd : ‖d‖ ≤ L := by
      have h2 := norm_nonneg dOld
      simp only [hL]
      linarith
    have hLo : ‖dOld‖ ≤ L := by
      have h1 := norm_nonneg d
      simp only [hL]
      linarith
    set εc : ℕ → ℝ := fun q => min (εσ q) (δold q) with hεc
    have hεcpos : ∀ q, 0 < εc q := by
      intro q
      have h1 : 0 < εσ q := hεpos (σ q)
      have h2 : 0 < δold q := hδpos q
      simpa [hεc] using lt_min h1 h2
    obtain ⟨ρ, hρpos, hρle, hρlt⟩ :=
      Hilbert16.TerminalRecords.refinedRadii_proof s r εc L hLpos hspos hrpos hrdisj hεcpos
    have hρε : ∀ q, ρ q * ‖d‖ < εσ q := by
      intro q
      have h1 : ρ q * L < εc q := hρlt q
      have h2 : εc q ≤ εσ q := by simpa [hεc] using min_le_left _ _
      have h3 : ρ q * ‖d‖ ≤ ρ q * L :=
        mul_le_mul_of_nonneg_left hLd (le_of_lt (hρpos q))
      exact lt_of_le_of_lt h3 (lt_of_lt_of_le h1 h2)
    have hρδ : ∀ q, ρ q * ‖dOld‖ < δold q := by
      intro q
      have h1 : ρ q * L < εc q := hρlt q
      have h2 : εc q ≤ δold q := by simpa [hεc] using min_le_right _ _
      have h3 : ρ q * ‖dOld‖ ≤ ρ q * L :=
        mul_le_mul_of_nonneg_left hLo (le_of_lt (hρpos q))
      exact lt_of_le_of_lt h3 (lt_of_lt_of_le h1 h2)
    have hρhalf : ∀ q, ρ q < s q / 2 := by
      intro q
      have h1 : ρ q ≤ r q := hρle q
      have h2 : r q < s q / 2 := hrhalf q
      linarith
    have hρdisjR : ∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball (s q₁) (ρ q₁)) (Metric.ball (s q₂) (ρ q₂)) :=
      Hilbert16.TerminalRecords.shrunkenDisjointBalls_proof s r ρ hrdisj hρle
    set center : ℕ → Space 1 := fun q _ => s q with hcenter
    set U' : Set (Space 1) := ⋃ q, Metric.ball (center q) (ρ q) with hU'
    have hopen' : IsOpen U' := isOpen_iUnion fun q => Metric.isOpen_ball
    have hcenter_eq : ∀ q, center q = fun _ => s q := fun q => rfl
    have hU'mem : ∀ S ∈ U', ∃ q, S ∈ Metric.ball (center q) (ρ q) := by
      intro S hS
      rw [hU'] at hS
      exact Set.mem_iUnion.mp hS
    have hsub' : ∀ q, Metric.ball (center q) (ρ q) ⊆ U' := by
      intro q x hx
      rw [hU']
      exact Set.mem_iUnion.mpr ⟨q, hx⟩
    have hmem' : ∀ q, center q ∈ U' :=
      fun q => hsub' q (Metric.mem_ball_self (hρpos q))
    have hspacedisj' : ∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball (center q₁) (ρ q₁))
          (Metric.ball (center q₂) (ρ q₂)) := by
      intro q₁ q₂ hne
      have h := Hilbert16.TerminalRecords.space1BallsDisjoint_proof s ρ hρdisjR q₁ q₂ hne
      simpa [hcenter_eq] using h
    have hposU' : ∀ S ∈ U', 0 < S ⟨0, by omega⟩ := by
      intro S hS
      obtain ⟨q, hq⟩ := hU'mem S hS
      have hball : dist S (center q) < ρ q := Metric.mem_ball.mp hq
      have hle : ‖(S - center q) ⟨0, by omega⟩‖ ≤ ‖S - center q‖ :=
        norm_le_pi_norm _ _
      have heq : (S - center q) ⟨0, by omega⟩ = S ⟨0, by omega⟩ - s q := by
        simp [hcenter, Pi.sub_apply]
      rw [heq] at hle
      have hdist : dist S (center q) = ‖S - center q‖ := by
        rw [dist_eq_norm]
      rw [hdist] at hball
      have habs : |S ⟨0, by omega⟩ - s q| < ρ q := by
        simpa [Real.norm_eq_abs] using lt_of_le_of_lt hle hball
      have hr : ρ q < s q / 2 := hρhalf q
      have hs0 : 0 < s q := hspos q
      have habs' : -(ρ q) < S ⟨0, by omega⟩ - s q := by
        have := abs_lt.mp habs
        exact this.1
      linarith
    obtain ⟨F, hall⟩ := Hilbert16.TerminalRecords.singleScaleSignature_proof
    obtain ⟨flag, hsat, hscale, hbg⟩ :=
      Hilbert16.TerminalRecords.singleScaleFlagSequence_proof F hall (Z ∘ σ)
        T.coordinate hdivτ'
    have hscale' : ∀ q, flag.scale q ⟨0, by omega⟩ = s q := by
      intro q
      have h := hscale q
      simpa [hs, Function.comp] using h
    obtain ⟨C, hCOrd, hCfree, hCrefFun, hCsat⟩ :
        ∃ C : RealFlagCoordinates F 0 (0 : Space 0),
          C.ordinaryDomain = Set.univ ∧ C.freeDomain = U' ∧
          C.reference = center ∧ Saturated C.flag := by
      refine ⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, U', hopen',
        id, analyticOnNhd_id, fun _ _ => 0, analyticOnNhd_const, 1, zero_lt_one,
        ?_, ?_, ?_, ?_, center, ?_, ?_, ?_, flag, hsat, ?_, ?_⟩,
        rfl, rfl, rfl, hsat⟩
      · intro t _
        simp
      · intro t _ S hS i
        have hpos : 0 < S ⟨0, by omega⟩ := hposU' S hS
        have hi : i = Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
        rw [hi]
        show 0 < (Fin.append t S) (Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1))
        rw [Fin.append_right]
        exact hpos
      · intro t _ S _hS j
        have hfree : F.freeNode j = j := Subsingleton.elim _ _
        have hj : j = (⟨0, by omega⟩ : Fin 1) := Subsingleton.elim _ _
        have hi : F.freeNode j = Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1) := by
          rw [hfree, hj]
          rfl
        rw [hi]
        show (Fin.append t S) (Fin.natAdd 0 (⟨0, by omega⟩ : Fin 1)) = S j
        rw [Fin.append_right, hj]
      · intro t _ S _hS i hi
        exact absurd (hall i) hi
      · intro q
        trivial
      · intro q
        have heq : (fun j : Fin 1 => center q (Fin.natAdd 0 j)) = center q := by
          funext j
          have hj0 : j = ⟨0, by omega⟩ := Subsingleton.elim _ _
          rw [hj0]
        rw [heq]
        exact hmem' q
      · have hlim : (fun q => (fun j : Fin 0 => center q (Fin.castAdd 1 j))) = fun _ => (0 : Space 0) := by
          funext q
          exact Subsingleton.elim _ _
        rw [hlim]
        exact tendsto_const_nhds
      · intro q
        funext i
        have hi0 : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
        rw [hi0, hscale' q, hcenter_eq q]
        rfl
      · intro q
        rw [hbg q]
        rfl
    set qOf : Space 1 → ℕ := fun S =>
      if h : ∃ q, S ∈ Metric.ball (center q) (ρ q) then Classical.choose h else 0 with hqOf
    have hqOf_spec : ∀ (S : Space 1) (q : ℕ),
        S ∈ Metric.ball (center q) (ρ q) → qOf S = q := by
      intro S q hmem
      have hex : ∃ q', S ∈ Metric.ball (center q') (ρ q') := ⟨q, hmem⟩
      have hch : qOf S = Classical.choose hex := by
        simp only [hqOf]
        exact dite_eq_left hex
      have hspec : S ∈ Metric.ball (center (Classical.choose hex))
        (ρ (Classical.choose hex)) := Classical.choose_spec hex
      have hun := Hilbert16.TerminalRecords.disjointBallUnique_proof center ρ
        hspacedisj' S _ _ hspec hmem
      rw [hch]
      exact hun
    set g : ℕ → Space 1 → Space ((a + n + extra) + T.added) := fun q S =>
      Gq q + ((S ⟨0, by omega⟩ - s q) • d) with hg
    set map' : Space 1 → Space ((a + n + extra) + T.added) := fun S =>
      Gq (qOf S) + ((S ⟨0, by omega⟩ - s (qOf S)) • d) with hmap'
    have hgcont : ∀ q, Continuous (g q) := by
      intro q
      have heval : Continuous (fun S : Space 1 => S ⟨0, by omega⟩) :=
        continuous_apply _
      have hsub : Continuous (fun S : Space 1 => S ⟨0, by omega⟩ - s q) :=
        heval.sub continuous_const
      have hsmul : Continuous (fun S : Space 1 => ((S ⟨0, by omega⟩ - s q) • d)) :=
        hsub.smul continuous_const
      have hadd : Continuous (fun S : Space 1 => Gq q + ((S ⟨0, by omega⟩ - s q) • d)) :=
        continuous_const.add hsmul
      simpa [hg] using hadd
    have hagree : ∀ q (S : Space 1), S ∈ Metric.ball (center q) (ρ q) →
        map' S = g q S := by
      intro q S hmem
      have hq : qOf S = q := hqOf_spec S q hmem
      simp only [hmap', hg]
      rw [hq]
    have hcontU : ContinuousOn map' U' := by
      rw [hU']
      exact Hilbert16.TerminalRecords.openCoverContinuity_proof
        _ (fun q => Metric.isOpen_ball) _ _ hgcont hagree
    set freePart : Space (0 + 1) → Space 1 := fun x j => x (Fin.natAdd 0 j) with hfreePart
    have hfreeCont : Continuous freePart :=
      continuous_pi fun j => continuous_apply _
    have hdom : ∀ x : Space (0 + 1), x ∈ C.domain ↔ freePart x ∈ U' := by
      intro x
      simp only [RealFlagCoordinates.domain, hCOrd, hCfree, hfreePart,
        Set.mem_setOf_eq, Set.mem_univ, true_and]
    set mmap : Space (0 + 1) → Space ((a + n + extra) + T.added) :=
      map' ∘ freePart with hmmap
    have hmapsTo : Set.MapsTo freePart C.domain U' := fun x hx => (hdom x).mp hx
    have hmapCont : ContinuousOn mmap C.domain := by
      rw [hmmap]
      exact hcontU.comp hfreeCont.continuousOn hmapsTo
    have href : ∀ q, freePart (C.reference q) = center q := by
      intro q
      rw [hCrefFun]
    have hhit : ∀ q, mmap (C.reference q) =
        Fin.append (sequence (T.subsequence (σ q)))
          (T.graph.branch (sequence (T.subsequence (σ q)))) := by
      intro q
      have hS : freePart (C.reference q) = center q := href q
      have hmem : freePart (C.reference q) ∈ Metric.ball (center q) (ρ q) := by
        rw [hS]
        exact Metric.mem_ball_self (hρpos q)
      have hq : qOf (freePart (C.reference q)) = q := hqOf_spec _ q hmem
      have hval : (freePart (C.reference q)) ⟨0, by omega⟩ = s q := by
        rw [hS, hcenter_eq q]
      have hmap : map' (freePart (C.reference q)) =
          Gq q + (((freePart (C.reference q)) ⟨0, by omega⟩ - s q) • d) := by
        have := hagree q _ hmem
        simpa [hg] using this
      rw [hmmap]
      show map' (freePart (C.reference q)) = _
      rw [hmap, hval]
      simp only [sub_self, zero_smul, add_zero, hGq, hZ, Function.comp]
    have htarget : ∀ x ∈ C.domain, mmap x ∈ T.domain := by
      intro x hx
      have hS : freePart x ∈ U' := (hdom x).mp hx
      obtain ⟨q, hqmem⟩ := hU'mem _ hS
      have hq : qOf (freePart x) = q := hqOf_spec _ q hqmem
      have hx0 : (freePart x) ⟨0, by omega⟩ ∈ Metric.ball (s q) (ρ q) :=
        Hilbert16.TerminalRecords.space1BallTransfer_proof s ρ center
          hcenter_eq q _ hqmem
      have himg : Gq q + (((freePart x) ⟨0, by omega⟩ - s q) • d) ∈
          Metric.ball (Gq q) (εσ q) :=
        Hilbert16.TerminalRecords.affineBallImage_proof Gq s d ρ εσ hρε q _ hx0
      have hmap : mmap x = Gq q + (((freePart x) ⟨0, by omega⟩ - s q) • d) := by
        rw [hmmap]
        show map' (freePart x) = _
        have := hagree q _ hqmem
        simpa [hg, hq] using this
      rw [hmap]
      exact hεsub' q himg
    have hδdisj' : ∀ q₁ q₂, q₁ ≠ q₂ →
        Disjoint (Metric.ball (Oσ q₁) (δold q₁))
          (Metric.ball (Oσ q₂) (δold q₂)) := hδdisj
    set rOf : Space (a + n + extra) → ℕ := fun z =>
      if h : ∃ q, z ∈ Metric.ball (Oσ q) (δold q) then Classical.choose h else 0 with hrOf
    have hrOf_spec : ∀ (z : Space (a + n + extra)) (q : ℕ),
        z ∈ Metric.ball (Oσ q) (δold q) → rOf z = q := by
      intro z q hmem
      have hex : ∃ q', z ∈ Metric.ball (Oσ q') (δold q') := ⟨q, hmem⟩
      have hch : rOf z = Classical.choose hex := by
        simp only [hrOf]
        exact dite_eq_left hex
      have hspec : z ∈ Metric.ball (Oσ (Classical.choose hex))
        (δold (Classical.choose hex)) := Classical.choose_spec hex
      have hun := Hilbert16.TerminalRecords.disjointBallUnique_proof Oσ δold
        hδdisj' z _ _ hspec hmem
      rw [hch]
      exact hun
    set recover : Space (a + n + extra) → ℝ := fun z =>
      (z j0' - Oσ (rOf z) j0') + s (rOf z) with hrecover
    have hdOld0 : dOld j0' = 1 := rfl
    have hold_eq : ∀ (x : Space (0 + 1)) (q : ℕ),
        freePart x ∈ Metric.ball (center q) (ρ q) →
        (fun j => mmap x (Fin.castAdd T.added j)) =
          Oσ q + (((freePart x) ⟨0, by omega⟩ - s q) • dOld) := by
      intro x q hmem
      have hq : qOf (freePart x) = q := hqOf_spec _ q hmem
      have hmap : mmap x = Gq q + (((freePart x) ⟨0, by omega⟩ - s q) • d) := by
        rw [hmmap]
        show map' (freePart x) = _
        have := hagree q _ hmem
        simpa [hg, hq] using this
      funext j
      rw [hmap]
      simp only [Pi.add_apply, Pi.smul_apply]
      have eG : Gq q (Fin.castAdd T.added j) = Oσ q j := by
        simp only [hGq, hZ, hOσ, hO, Function.comp, Fin.append_left]
      have ed : d (Fin.castAdd T.added j) = dOld j := rfl
      rw [eG, ed]
    have hfree : ∀ x ∈ C.domain,
        recover (fun j => mmap x (Fin.castAdd T.added j)) =
          x (Fin.natAdd 0 ⟨0, by omega⟩) := by
      intro x hx
      have hS : freePart x ∈ U' := (hdom x).mp hx
      obtain ⟨q, hqmem⟩ := hU'mem _ hS
      have hx0 : (freePart x) ⟨0, by omega⟩ ∈ Metric.ball (s q) (ρ q) :=
        Hilbert16.TerminalRecords.space1BallTransfer_proof s ρ center
          hcenter_eq q _ hqmem
      have heq := hold_eq x q hqmem
      have hmem_old : (fun j => mmap x (Fin.castAdd T.added j)) ∈
          Metric.ball (Oσ q) (δold q) := by
        rw [heq]
        exact Hilbert16.TerminalRecords.affineBallImage_proof Oσ s dOld ρ δold
          hρδ q _ hx0
      have hr : rOf (fun j => mmap x (Fin.castAdd T.added j)) = q :=
        hrOf_spec _ q hmem_old
      have hrec : recover (fun j => mmap x (Fin.castAdd T.added j)) =
          (((fun j => mmap x (Fin.castAdd T.added j)) j0' - Oσ q j0') + s q) := by
        simp only [hrecover]
        rw [hr]
      rw [hrec, heq]
      simp only [Pi.add_apply, Pi.smul_apply, hdOld0, smul_eq_mul, mul_one]
      have hSx : x (Fin.natAdd 0 ⟨0, by omega⟩) = (freePart x) ⟨0, by omega⟩ := rfl
      rw [hSx]
      ring
    refine ⟨1, 1, 0, F, 0, C, mmap, hmapCont, σ, hσmono, hhit, htarget,
      ⟨0, by omega⟩, recover, ?_⟩
    intro x hx
    exact hfree x hx

#print axioms conditionalBranchDivergent_proof

/-- Full conditional flag data: the divergent coordinate lies in the old
block or the added block; apply the corresponding subcase. -/
theorem conditionalFlagConstruction_proof :
    Hilbert16.TerminalRecords.ConditionalFlagConstructionStatement := by
  intro a n m extra S G sequence T hzero
  have key : ∀ i : Fin ((a + n + extra) + T.added),
      T.coordinate = i → Nonempty (CompiledFlagData T) :=
    fun i => Fin.addCases
      (fun j0 hc =>
        Hilbert16.TerminalRecords.conditionalOldDivergent_proof T hzero j0 hc)
      (fun j1 hc =>
        Hilbert16.TerminalRecords.conditionalBranchDivergent_proof T hzero j1 hc)
      i
  exact key T.coordinate rfl

#print axioms conditionalFlagConstruction_proof

/-- Tail shifts preserve saturation: scales and backgrounds reindex, and
height comparisons transfer both ways by cofinality. -/
theorem shiftedFlag_proof :
    Hilbert16.TerminalRecords.ShiftedFlagStatement := by
  classical
  intro m k F A hsat N₀
  have hshift : StrictMono (fun q => q + N₀) := by
    intro a b hab
    show a + N₀ < b + N₀
    omega
  have hshiftT : Tendsto (fun q => q + N₀) atTop atTop :=
    hshift.tendsto_atTop
  have hshiftEv : ∀ (P : ℕ → Prop), (∀ᶠ q in atTop, P q) →
      ∀ᶠ q in atTop, P (q + N₀) := by
    intro P hP
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hP
    exact eventually_atTop.mpr ⟨N₁, fun q hq => hN₁ (q + N₀) (by omega)⟩
  have hunshiftEv : ∀ (P : ℕ → Prop), (∀ᶠ q in atTop, P (q + N₀)) →
      ∀ᶠ q in atTop, P q := by
    intro P hP
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hP
    refine eventually_atTop.mpr ⟨N₁ + N₀, fun q hq => ?_⟩
    have hq0 : N₀ ≤ q := by omega
    have hmem := hN₁ (q - N₀) (by omega)
    rwa [Nat.sub_add_cancel hq0] at hmem
  obtain ⟨B, hBsat, hBscale, hBbg, hBlim⟩ :
      ∃ B : FlagSequence F, Saturated B ∧
        (∀ q, B.scale q = A.scale (q + N₀)) ∧
        (∀ q, B.background q = A.background (q + N₀)) ∧
        B.backgroundLimit = A.backgroundLimit := by
    refine ⟨⟨fun q => A.scale (q + N₀), ?_, ?_, ?_,
      fun q => A.background (q + N₀), A.backgroundLimit, ?_, ?_⟩,
      ?_, (fun q => rfl), (fun q => rfl), rfl⟩
    · intro q i
      show 0 < A.scale (q + N₀) i
      exact A.positive _ _
    · intro i
      show Tendsto (fun q => A.scale (q + N₀) i) atTop atTop
      exact (A.diverges i).comp hshiftT
    · intro i j h
      show Tendsto (fun q => A.scale (q + N₀) j / A.scale (q + N₀) i) atTop (𝓝 0)
      exact (A.hierarchy i j h).comp hshiftT
    · show Tendsto (fun q => A.background (q + N₀)) atTop (𝓝 A.backgroundLimit)
      exact A.background_converges.comp hshiftT
    · intro q i hi
      show Real.log (A.scale (q + N₀) i) =
        ∑ j, F.coefficient i j * A.scale (q + N₀) j + A.background (q + N₀) i
      exact A.exact_dependency (q + N₀) i hi
    · refine And.intro ?_ ?_
      · intro i j hij
        rcases hsat.1 i j hij with ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩ | h
        · apply Or.inl
          have g1 : ∃ N : ℕ, ∀ᶠ q in atTop, A.scale (q + N₀) i ≤
              (Real.exp^[N]) (A.scale (q + N₀) j) := ⟨N₁, hshiftEv _ hN₁⟩
          have g2 : ∃ N : ℕ, ∀ᶠ q in atTop, A.scale (q + N₀) j ≤
              (Real.exp^[N]) (A.scale (q + N₀) i) := ⟨N₂, hshiftEv _ hN₂⟩
          exact And.intro g1 g2
        · apply Or.inr
          intro N
          exact hshiftEv _ (h N)
      · intro i j hi hj hsame
        have hsameA : SameHeight A i j :=
          And.intro
            (by obtain ⟨N₁, hN₁⟩ := hsame.1; exact ⟨N₁, hunshiftEv _ hN₁⟩)
            (by obtain ⟨N₂, hN₂⟩ := hsame.2; exact ⟨N₂, hunshiftEv _ hN₂⟩)
        obtain ⟨hlt, hlim⟩ := hsat.2 i j hi hj hsameA
        refine ⟨hlt, ?_⟩
        show Tendsto (fun q => Real.log (A.scale (q + N₀) j) /
          Real.log (A.scale (q + N₀) i)) atTop (𝓝 0)
        exact hlim.comp hshiftT
  exact ⟨B, hBsat, hBscale, hBbg, hBlim⟩

#print axioms shiftedFlag_proof

/-- Keep domains, scales and backgrounds; shift reference and flag past
bad anchor indices for full scalar coverage. -/
theorem shiftedCoordinates_proof :
    Hilbert16.TerminalRecords.ShiftedCoordinatesStatement := by
  classical
  intro a n m extra S G sequence T F input P N
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp N.scalar_flag.covered
  set sub : ℕ → ℕ := fun q => q + N₀ with hsub
  have hsubmono : StrictMono sub := by
    intro x y hxy
    show x + N₀ < y + N₀
    omega
  have hshiftT : Tendsto (fun q => q + N₀) atTop atTop :=
    hsubmono.tendsto_atTop
  obtain ⟨B, hBsat, hBscale, hBbg, hBlim⟩ :=
    Hilbert16.TerminalRecords.shiftedFlag_proof F.coordinates.flag
      F.coordinates.flag_saturated N₀
  refine ⟨⟨F.coordinates.ordinaryDomain, F.coordinates.ordinary_open,
    F.coordinates.ordinary_contains, F.coordinates.freeDomain,
    F.coordinates.free_open, F.coordinates.scale, F.coordinates.scale_analytic,
    F.coordinates.background, F.coordinates.background_analytic,
    F.coordinates.backgroundBound, F.coordinates.backgroundBound_positive,
    F.coordinates.background_bounded, ?_, ?_, ?_,
    (fun q => F.coordinates.reference (q + N₀)), ?_, ?_, ?_,
    B, ?_, ?_, ?_⟩,
    sub, hsubmono, rfl, rfl, rfl, rfl, rfl, ?_, ?_, hBsat, ?_, ?_⟩
  · intro t ht S hS i
    exact F.coordinates.positive t ht S hS i
  · intro t ht S hS j
    exact F.coordinates.free_identity t ht S hS j
  · intro t ht S hS i hi
    exact F.coordinates.dependency t ht S hS i hi
  · intro q
    exact F.coordinates.reference_ordinary (q + N₀)
  · intro q
    exact F.coordinates.reference_free (q + N₀)
  · exact F.coordinates.ordinary_limit.comp hshiftT
  · exact hBsat
  · intro q
    exact (hBscale q).trans (F.coordinates.reference_scale (q + N₀))
  · intro q
    exact (hBbg q).trans (F.coordinates.reference_background (q + N₀))
  · intro q
    rfl
  · intro q
    show F.coordinates.reference (q + N₀) ∈ N.scalar.core.realDomain
    exact hN₀ _ (by omega)
  · intro q i
    rw [hBscale q]
  · intro q i
    rw [hBbg q]

#print axioms shiftedCoordinates_proof

/-- Tail shifts reflect limits: convergence along `q + N₀` gives convergence
of the original sequence, since every large index is a shifted index. -/
theorem tailTendsto_proof {X : Type} [TopologicalSpace X] (f : ℕ → X) (N₀ : ℕ)
    {l : Filter X} (h : Filter.Tendsto (fun q => f (q + N₀)) Filter.atTop l) :
    Filter.Tendsto f Filter.atTop l := by
  rw [Filter.tendsto_def] at h ⊢
  intro s hs
  have hev := h s hs
  obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.mp hev
  refine Filter.mem_atTop_sets.mpr ⟨N₁ + N₀, fun q hq => ?_⟩
  have hq0 : N₀ ≤ q := by omega
  have hmem' : f ((q - N₀) + N₀) ∈ s := hN₁ (q - N₀) (by omega)
  have heq : (q - N₀) + N₀ = q := Nat.sub_add_cancel hq0
  rwa [heq] at hmem'

#print axioms tailTendsto_proof

/-- Tail-domain packet assembly: shifted full-coverage coordinates carry the
same domains, scales and backgrounds; call routing transports via
`primitiveMapTransport_proof` (ordinary direct, primitive by model-split
helper with tail reflection); anchors are the shifted reference. -/
theorem packetAssembly_proof :
    Hilbert16.TerminalRecords.PacketAssemblyStatement := by
  classical
  intro a n m extra S G sequence T F input P N
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp N.scalar_flag.covered
  set sub : ℕ → ℕ := fun q => q + N₀ with hsub
  have hsubmono : StrictMono sub := by
    intro x y hxy
    show x + N₀ < y + N₀
    omega
  have hshiftT : Tendsto sub atTop atTop := hsubmono.tendsto_atTop
  obtain ⟨B, hBsat, hBscale, hBbg, hBlim⟩ :=
    Hilbert16.TerminalRecords.shiftedFlag_proof F.coordinates.flag
      F.coordinates.flag_saturated N₀
  set C' : RealFlagCoordinates F.signature F.ordinaryCount F.point :=
    ⟨F.coordinates.ordinaryDomain, F.coordinates.ordinary_open,
    F.coordinates.ordinary_contains, F.coordinates.freeDomain,
    F.coordinates.free_open, F.coordinates.scale, F.coordinates.scale_analytic,
    F.coordinates.background, F.coordinates.background_analytic,
    F.coordinates.backgroundBound, F.coordinates.backgroundBound_positive,
    F.coordinates.background_bounded, F.coordinates.positive,
    F.coordinates.free_identity, F.coordinates.dependency,
    (fun q => F.coordinates.reference (q + N₀)),
    (fun q => F.coordinates.reference_ordinary (q + N₀)),
    (fun q => F.coordinates.reference_free (q + N₀)),
    (F.coordinates.ordinary_limit.comp hshiftT),
    B, hBsat,
    (fun q => (hBscale q).trans (F.coordinates.reference_scale (q + N₀))),
    (fun q => (hBbg q).trans (F.coordinates.reference_background (q + N₀)))⟩ with hC'
  have hRef : ∀ q, C'.reference q = F.coordinates.reference (sub q) := fun q => rfl
  have hCov : ∀ q, C'.reference q ∈ N.scalar.core.realDomain := by
    intro q
    show F.coordinates.reference (q + N₀) ∈ N.scalar.core.realDomain
    exact hN₀ _ (by omega)
  have hOrd : C'.ordinaryDomain = F.coordinates.ordinaryDomain := rfl
  have hFree : C'.freeDomain = F.coordinates.freeDomain := rfl
  have hScale : C'.scale = F.coordinates.scale := rfl
  have hBg : C'.background = F.coordinates.background := rfl
  have hDom : C'.domain = F.coordinates.domain := by
    simp only [RealFlagCoordinates.domain, hOrd, hFree]
  have hrawDom : ∀ j, (P.raw j).core.realDomain ⊆ C'.domain := by
    intro j
    rw [hDom]
    exact (P.raw_flag j).domain
  have hrawCov : ∀ (j : Fin T.equationCount),
      ∀ᶠ q in atTop, C'.reference q ∈ (P.raw j).core.realDomain := by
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
  have hinput : ∀ j, Nonempty (TerminalCallFlagInput (T.call j) C' F.map) := by
    intro j
    cases hj : input j with
    | ordinary arguments analytic identity room room_open admitted extension
        extension_analytic extension_identity =>
      refine ⟨.ordinary arguments (by simpa [hOrd] using analytic) ?_ room room_open ?_
        extension extension_analytic extension_identity⟩
      · intro x hx
        exact identity x (by simpa [hDom] using hx)
      · intro t ht
        exact admitted t (by simpa [hOrd] using ht)
    | primitive A identity =>
      obtain ⟨A', hArgs⟩ := Hilbert16.TerminalRecords.primitiveMapTransport_proof
        (T.call j).primitive.model F.coordinates C' sub N₀ hsub
        hOrd hScale hRef hDom hshiftT A
      refine ⟨.primitive A' ?_⟩
      intro x hx
      rw [hArgs]
      exact identity x (by simpa [hDom] using hx)
  have input' : ∀ j, TerminalCallFlagInput (T.call j) C' F.map :=
    fun j => Classical.choice (hinput j)
  have hAdmC : ∀ q, C'.reference q ∈ N.scalar.core.realDomain := hCov
  have hFlagScale : ∀ (q : ℕ) (i : Fin F.scaleCount),
      C'.flag.scale q i =
        Real.exp (N.scalar.core.realLogarithm (C'.reference q) (hAdmC q) i).value.re := by
    intro q i
    have h1 := C'.reference_scale q
    have h2 := N.scalar_flag.scales (C'.reference q) (hAdmC q)
    have h3 : N.scalar.scale (C'.reference q) i =
        Real.exp (N.scalar.core.realLogarithm (C'.reference q) (hAdmC q) i).value.re := by
      simp only [RealPacketField.scale, dif_pos (hAdmC q)]
    have h2' : N.scalar.scale (C'.reference q) = C'.scale (C'.reference q) := by
      rw [hScale]
      exact h2
    rw [h1, ← congrFun h2' i, h3]
  have hFlagBg : ∀ (q : ℕ) (i : Fin F.scaleCount),
      C'.flag.background q i =
        (N.scalar.core.realBackground (C'.reference q) (hAdmC q) i).value.re := by
    intro q i
    have h1 := C'.reference_background q
    have h2 := N.scalar_flag.backgrounds (C'.reference q) (hAdmC q) i
    have h3 : ((C'.background (fun k => C'.reference q (Fin.castAdd F.freeCount k)) i : ℂ)).re =
        C'.background (fun k => C'.reference q (Fin.castAdd F.freeCount k)) i := by
      simp
    rw [h1]
    have h4 := congrArg Complex.re h2
    rw [hBg] at h4
    simpa [h3] using h4.symm
  let anchors : PacketRegimeWitness N.scalar.core :=
    ⟨C'.reference, hAdmC, C'.ordinary_limit, C'.flag, C'.flag_saturated,
      hFlagScale, hFlagBg⟩
  have hmapCont : ContinuousOn F.map C'.domain := by simpa [hDom] using F.map_continuous
  have htarget : ∀ x ∈ N.scalar.core.realDomain, F.map x ∈ T.domain := by
    intro x hx
    exact F.target_room x (hscDom hx)
  have hsubMono : StrictMono (F.subsequence ∘ sub) := F.strictMono.comp hsubmono
  have hhit : ∀ q, F.map (anchors.point q) =
      Fin.append (sequence (T.subsequence ((F.subsequence ∘ sub) q)))
        (T.graph.branch (sequence (T.subsequence ((F.subsequence ∘ sub) q)))) := by
    intro q
    show F.map (C'.reference q) = _
    rw [hRef q]
    exact F.hit (sub q)
  refine ⟨F.scaleCount, F.freeCount, F.ordinaryCount,
    F.signature, F.point, C', P.Tag, P.raw, ?_, F.map, hmapCont, input', Set.univ, isOpen_univ,
    (fun _ => Set.mem_univ _), ?_,
    N.normalized, N.exponent, N.positive, ?_, ?_, ?_, N.scalar, ?_,
    N.scalar_positive, ?_, ?_, (fun x hx _ => htarget x hx), anchors, (fun q => rfl), _,
    hsubMono, hhit, F.retainedFree, (fun _ => F.recover), ?_⟩
  · intro j
    refine ⟨hrawDom j, ?_, ?_, hrawCov j⟩
    · intro x hx
      have h := (P.raw_flag j).scales x hx
      rw [hScale]
      simpa using h
    · intro x hx i
      have h := (P.raw_flag j).backgrounds x hx i
      rw [hBg]
      simpa using h
  · intro j x hx _
    exact P.raw_identity j x hx
  · intro j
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
  · intro j
    exact N.raw_room j
  · intro j x hx
    exact N.normalization j x hx
  · refine ⟨hscDom, ?_, ?_, hscCov⟩
    · intro x hx
      have h := N.scalar_flag.scales x hx
      rw [hScale]
      simpa using h
    · intro x hx i
      have h := N.scalar_flag.backgrounds x hx i
      rw [hBg]
      simpa using h
  · intro j
    exact N.scalar_room j
  · intro x hx
    exact N.sum_squares x hx
  · intro _
    refine Filter.Eventually.of_forall fun x hx _ hx0 => ?_
    exact F.free_recovery x (by simpa [hDom] using hscDom hx)

#print axioms packetAssembly_proof

/-- Conditional package-2 assembly implication (with the premise
`hzero`): the conditional flag construction and packet assembly reduce a
total-zero divergent graph to a full packet system modulo call routing,
expression packets and normalization (`F2`, `F3`, `F4`). -/
theorem conditionalPackage2Assembly_proof
    (hF2 : Hilbert16.TerminalRecords.CallRoutingStatement)
    (hF3 : Hilbert16.TerminalRecords.ExpressionPacketStatement)
    (hF4 : Hilbert16.TerminalRecords.NormalizationStatement)
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence)
    (hzero : ∀ q, sequence q ∈ G.zeros) :
    Nonempty (CommonFlagPacketSystem T) := by
  classical
  obtain ⟨F⟩ := Hilbert16.TerminalRecords.conditionalFlagConstruction_proof T hzero
  have input : ∀ j, TerminalCallFlagInput (T.call j) F.coordinates F.map :=
    fun j => Classical.choice (hF2 F j)
  obtain ⟨P⟩ := hF3 F input
  obtain ⟨N⟩ := hF4 F input P
  exact Hilbert16.TerminalRecords.packetAssembly_proof F input P N

#print axioms conditionalPackage2Assembly_proof

end Hilbert16.TerminalRecords

namespace Hilbert16.Blueprint.Packages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

end Hilbert16.Blueprint.Packages
