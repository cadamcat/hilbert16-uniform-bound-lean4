import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Matching.JetLifts.WordsThrough
import Hilbert16.Blueprint.Systems
import Hilbert16.GeneratorJets.SplitStatements
/-!
# Projection jets and finite word membership.

Independent jets of `F ∘ S.original` in the enlarged coordinates are small
jets of `F` (or vanish in an extra direction), by the chain rule for the
linear coordinate projection. Every short word lies in `wordsThrough`, and
 jets depend only on germs.
-/

noncomputable section

namespace Hilbert16.GeneratorJets

open Hilbert16.Blueprint Filter
open scoped Topology

variable {a n m extra : ℕ} {S : Blueprint.OpenSystem a n m}

/-- The old-coordinate projection as a continuous linear map. -/
private def projCLM : Blueprint.Space (a + n + extra) →L[ℝ] Blueprint.Space (a + n) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd extra i)

private theorem projCLM_apply (z : Blueprint.Space (a + n + extra)) (i : Fin (a + n)) :
    projCLM (a := a) (n := n) (extra := extra) z i = z (Fin.castAdd extra i) := rfl

private theorem original_eq_proj (z : Blueprint.Space (a + n + extra)) :
    S.original extra z = projCLM z := by
  funext i
  rfl

/-- Zero-padding section of the projection. -/
private def padCLM : Blueprint.Space (a + n) →L[ℝ] Blueprint.Space (a + n + extra) :=
  ContinuousLinearMap.pi fun j =>
    if h : j.val < a + n then ContinuousLinearMap.proj ⟨j.val, h⟩ else 0

private theorem proj_pad (y : Blueprint.Space (a + n)) :
    projCLM (a := a) (n := n) (extra := extra) (padCLM y) = y := by
  funext i
  show padCLM (a := a) (n := n) (extra := extra) y (Fin.castAdd extra i) = y i
  simp only [padCLM, ContinuousLinearMap.pi_apply]
  have hlt : (Fin.castAdd extra i).val < a + n := by
    rw [Fin.coe_castAdd]
    exact i.isLt
  rw [dif_pos hlt]
  simp only [ContinuousLinearMap.proj_apply]
  congr 1

/-- Differentiability descends through the projection. -/
private theorem comp_proj_differentiableAt (G : Blueprint.Space (a + n) → ℝ)
    (F : Blueprint.Space (a + n + extra) → ℝ)
    (hFG : ∀ z, F z = G (projCLM (a := a) (n := n) (extra := extra) z))
    (x : Blueprint.Space (a + n + extra)) (hF : DifferentiableAt ℝ F x) :
    DifferentiableAt ℝ G (projCLM x) := by
  let A : Blueprint.Space (a + n) → Blueprint.Space (a + n + extra) :=
    fun y => x + padCLM (a := a) (n := n) (extra := extra) (y - projCLM x)
  have hA : DifferentiableAt ℝ A (projCLM (a := a) (n := n) (extra := extra) x) := by
    apply DifferentiableAt.add (differentiableAt_const _)
    exact (padCLM (a := a) (n := n) (extra := extra)).differentiableAt.comp _
      ((differentiableAt_id.sub_const _))
  have hAx : A (projCLM (a := a) (n := n) (extra := extra) x) = x := by
    simp [A]
  have hGA : G = F ∘ A := by
    funext y
    show G y = F (A y)
    rw [hFG]
    congr 1
    show y = projCLM (a := a) (n := n) (extra := extra)
      (x + padCLM (a := a) (n := n) (extra := extra) (y - projCLM x))
    have e2 : projCLM (a := a) (n := n) (extra := extra)
        (padCLM (a := a) (n := n) (extra := extra) (y - projCLM x)) =
        y - projCLM (a := a) (n := n) (extra := extra) x := by
      have hsub : padCLM (a := a) (n := n) (extra := extra) (y - projCLM x) =
          padCLM (a := a) (n := n) (extra := extra) y -
            padCLM (a := a) (n := n) (extra := extra) (projCLM x) :=
        (map_sub _ _ _)
      rw [hsub, map_sub, proj_pad, proj_pad]
    rw [map_add, e2]
    abel
  rw [hGA]
  have hFx : DifferentiableAt ℝ F (A (projCLM (a := a) (n := n) (extra := extra) x)) := by
    rw [hAx]
    exact hF
  exact hFx.comp (projCLM (a := a) (n := n) (extra := extra) x) hA

/-- Chain rule for precomposition with the coordinate projection. -/
private theorem fderiv_comp_proj (G : Blueprint.Space (a + n) → ℝ)
    (x : Blueprint.Space (a + n + extra)) (v : Blueprint.Space (a + n + extra)) :
    fderiv ℝ (fun z => G (S.original extra z)) x v =
      fderiv ℝ G (S.original extra x) (projCLM (a := a) (n := n) (extra := extra) v) := by
  have hfun : (fun z => G (S.original extra z)) = G ∘ projCLM := by
    funext z
    rw [original_eq_proj]
    rfl
  rw [hfun]
  by_cases hG : DifferentiableAt ℝ G (projCLM (a := a) (n := n) (extra := extra) x)
  · rw [fderiv_comp x hG projCLM.differentiableAt, projCLM.hasFDerivAt.fderiv]
    show (fderiv ℝ G (projCLM (a := a) (n := n) (extra := extra) x))
        (projCLM (a := a) (n := n) (extra := extra) v) = _
    rw [original_eq_proj]
  · have hF : ¬ DifferentiableAt ℝ (G ∘ projCLM) x := by
      intro h
      exact hG (comp_proj_differentiableAt G _ (fun z => rfl) x h)
    rw [original_eq_proj, fderiv_zero_of_not_differentiableAt hF,
      fderiv_zero_of_not_differentiableAt hG]
    simp

/-- Projecting a basis vector in an old direction. -/
private theorem projCLM_single_old {j : Fin (a + n + extra)} {i : Fin (a + n)}
    (hji : Fin.castAdd extra i = j) :
    projCLM (a := a) (n := n) (extra := extra) (Pi.single j (1 : ℝ)) = Pi.single i 1 := by
  funext i'
  rw [projCLM_apply]
  show ((Pi.single j 1 : Blueprint.Space (a + n + extra))) (Fin.castAdd extra i') =
    ((Pi.single i 1 : Blueprint.Space (a + n))) i'
  rw [Pi.single_apply, Pi.single_apply]
  by_cases hii : i' = i
  · subst hii
    rw [hji]
    simp
  · have hne : Fin.castAdd extra i' ≠ j := by
      intro hcon
      apply hii
      have h2 : Fin.castAdd extra i' = Fin.castAdd extra i := hcon.trans hji.symm
      exact Fin.castAdd_injective _ _ h2
    simp [hne, hii]

/-- Projecting a basis vector in an extra direction gives zero. -/
private theorem projCLM_single_extra {j : Fin (a + n + extra)}
    (hj : ∀ i : Fin (a + n), Fin.castAdd extra i ≠ j) :
    projCLM (a := a) (n := n) (extra := extra) (Pi.single j (1 : ℝ)) = 0 := by
  funext i'
  rw [projCLM_apply]
  show ((Pi.single j 1 : Blueprint.Space (a + n + extra))) (Fin.castAdd extra i') =
    (0 : Blueprint.Space (a + n)) i'
  rw [Pi.single_apply]
  simp [hj i']

namespace ProjectionJets

/-- Unified jet dichotomy: all-old words push through the projection as
function identities; words with an extra index vanish as functions. -/
theorem jet_comp (F : Blueprint.Space (a + n) → ℝ) :
    ∀ w : List (Fin (a + n + extra)),
    ((∀ j ∈ w, ∃ i : Fin (a + n), Fin.castAdd extra i = j) →
      ∃ w' : List (Fin (a + n)), w'.length = w.length ∧
        (∀ x, Blueprint.independentJet w (fun z => F (S.original extra z)) x =
          Blueprint.independentJet w' F (S.original extra x))) ∧
    ((∃ j ∈ w, ∀ i : Fin (a + n), Fin.castAdd extra i ≠ j) →
      Blueprint.independentJet w (fun z => F (S.original extra z)) = fun _ => 0) := by
  intro w
  induction w with
  | nil =>
      refine ⟨fun _ => ⟨[], rfl, fun x => rfl⟩, fun hex => ?_⟩
      obtain ⟨j, hj, -⟩ := hex
      exact (List.not_mem_nil hj).elim
  | cons j rest ih =>
      obtain ⟨ihOld, ihExtra⟩ := ih
      refine ⟨?_, ?_⟩
      · intro hall
        obtain ⟨i, hi⟩ := hall j List.mem_cons_self
        have hrest : ∀ k ∈ rest, ∃ i₀ : Fin (a + n), Fin.castAdd extra i₀ = k :=
          fun k hk => hall k (List.mem_cons_of_mem _ hk)
        obtain ⟨w', hlen, hfun⟩ := ihOld hrest
        refine ⟨i :: w', by simp [hlen], fun x => ?_⟩
        show fderiv ℝ (Blueprint.independentJet rest (fun z => F (S.original extra z))) x
            (Pi.single j 1) = _
        rw [show Blueprint.independentJet rest (fun z => F (S.original extra z)) =
            (fun z => Blueprint.independentJet w' F (S.original extra z)) from funext hfun]
        show fderiv ℝ (fun z => Blueprint.independentJet w' F (S.original extra z)) x
            (Pi.single j 1) = _
        rw [fderiv_comp_proj (fun y => Blueprint.independentJet w' F y) x (Pi.single j 1)]
        rw [projCLM_single_old hi]
        rfl
      · intro hex
        have hzero_rest : ∀ _ : (∃ k ∈ rest, ∀ i : Fin (a + n), Fin.castAdd extra i ≠ k),
            Blueprint.independentJet rest (fun z => F (S.original extra z)) = fun _ => 0 :=
          fun hr => ihExtra hr
        have hvanish : Blueprint.independentJet (j :: rest)
            (fun z => F (S.original extra z)) = fun _ => 0 := by
          funext x
          show fderiv ℝ (Blueprint.independentJet rest _) x (Pi.single j 1) = 0
          by_cases hj : ∀ i : Fin (a + n), Fin.castAdd extra i ≠ j
          · by_cases hrest : ∀ k ∈ rest, ∃ i₀ : Fin (a + n), Fin.castAdd extra i₀ = k
            · obtain ⟨w', -, hfun⟩ := ihOld hrest
              have hfeq : Blueprint.independentJet rest (fun z => F (S.original extra z)) =
                  (fun z => Blueprint.independentJet w' F (S.original extra z)) :=
                funext hfun
              rw [hfeq, fderiv_comp_proj _ x (Pi.single j 1), projCLM_single_extra hj]
              simp
            · push Not at hrest
              obtain ⟨k, hkm, hk⟩ := hrest
              rw [hzero_rest ⟨k, hkm, hk⟩]
              simp
          · push Not at hj
            obtain ⟨i, hi⟩ := hj
            obtain ⟨k, hkrest, hk⟩ := hex
            have hkne : k ≠ j := by
              intro hcon
              subst hcon
              exact (hk i) hi |>.elim
            have hmem : k ∈ rest := by
              rcases List.mem_cons.mp hkrest with h | h
              · exact absurd h hkne
              · exact h
            rw [hzero_rest ⟨k, hmem, hk⟩]
            simp
        exact hvanish

/-- Function-level jet identity for all-old words. -/
theorem jet_comp_old (F : Blueprint.Space (a + n) → ℝ)
    (w : List (Fin (a + n + extra)))
    (hall : ∀ j ∈ w, ∃ i : Fin (a + n), Fin.castAdd extra i = j) :
    ∃ w' : List (Fin (a + n)), w'.length = w.length ∧
      (∀ x, Blueprint.independentJet w (fun z => F (S.original extra z)) x =
        Blueprint.independentJet w' F (S.original extra x)) :=
  (jet_comp F w).1 hall

/-- A word with an extra index vanishes as a function. -/
theorem jet_comp_extra_fun (F : Blueprint.Space (a + n) → ℝ)
    (w : List (Fin (a + n + extra)))
    (hex : ∃ j ∈ w, ∀ i : Fin (a + n), Fin.castAdd extra i ≠ j) :
    Blueprint.independentJet w (fun z => F (S.original extra z)) = fun _ => 0 :=
  (jet_comp F w).2 hex

/-- A jet in an extra direction of a pulled-back function vanishes. -/
theorem jet_comp_extra (F : Blueprint.Space (a + n) → ℝ)
    (w : List (Fin (a + n + extra))) (x : Blueprint.Space (a + n + extra))
    (hex : ∃ j ∈ w, ∀ i : Fin (a + n), Fin.castAdd extra i ≠ j) :
    Blueprint.independentJet w (fun z => F (S.original extra z)) x = 0 := by
  rw [jet_comp_extra_fun F w hex]

/-- Every short word lies in `wordsThrough`. -/
theorem wordsThrough_mem {r : ℕ} (w : List (Fin r)) (N : ℕ) (h : w.length ≤ N) :
    w ∈ Blueprint.wordsThrough r N := by
  unfold Blueprint.wordsThrough
  rw [Finset.mem_biUnion]
  refine ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le h), ?_⟩
  rw [Finset.mem_image]
  refine ⟨fun i : Fin w.length => w[i.val], Finset.mem_univ _, ?_⟩
  have hof : List.ofFn (fun i : Fin w.length => w[i.val]) = w := List.ofFn_getElem
  simp [hof]

/-- Independent jets depend only on germs. -/
theorem jet_agree {d : ℕ} (w : List (Fin d)) (f g : Blueprint.Space d → ℝ)
    (x : Blueprint.Space d) (h : f =ᶠ[nhds x] g) :
    Blueprint.independentJet w f x = Blueprint.independentJet w g x := by
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp h
  have key : ∀ y ∈ U, Blueprint.independentJet w f y = Blueprint.independentJet w g y := by
    induction w with
    | nil =>
        intro y hy
        exact hUsub hy
    | cons j rest ih =>
        intro y hy
        show fderiv ℝ (Blueprint.independentJet rest f) y (Pi.single j 1) =
          fderiv ℝ (Blueprint.independentJet rest g) y (Pi.single j 1)
        have heq : Blueprint.independentJet rest f =ᶠ[nhds y]
            Blueprint.independentJet rest g :=
          Filter.mem_of_superset (IsOpen.mem_nhds hUopen hy) (fun z hz => ih z hz)
        rw [heq.fderiv_eq]
  exact key x hxU

end ProjectionJets

/-- C2a bridge. -/
theorem C2a_proof : projectionJetOldStatement (a := a) (n := n) (m := m) (extra := extra)
    (S := S) := by
  intro F w x hall
  obtain ⟨w', hlen, hfun⟩ := ProjectionJets.jet_comp_old F w hall
  exact ⟨w', hlen, hfun x⟩

/-- C2b bridge. -/
theorem C2b_proof : projectionJetExtraStatement (a := a) (n := n) (m := m) (extra := extra)
    (S := S) := by
  intro F w x hex
  exact ProjectionJets.jet_comp_extra F w x hex

/-- M7 bridge. -/
theorem M7_proof : wordsThroughMemStatement := by
  intro r w N h
  exact ProjectionJets.wordsThrough_mem w N h

/-- M6 bridge. -/
theorem M6_proof : jetAgreeStatement := by
  intro d w f g x h
  exact ProjectionJets.jet_agree w f g x h

end Hilbert16.GeneratorJets
