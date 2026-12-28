import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.PowerSpecData
import Hilbert16.TerminalAnnuli.MixedCoordinates
/-!
# The additive layout equivalence

The eight argument blocks (clocks, action parameter, slow/left/right
profiles, state input, ordinary parameters) assemble into a linear
equivalence with the independent additive arguments, with an explicit
finite-append inverse. Built directly following the mixed-layout pattern;
semilinear transitivity combinators are avoided since their ring-hom
implicits do not elaborate here. Kernel certificates consume the continuous
version.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint
open Hilbert16.TerminalAnnuli

/-- First clock block. -/
def layClock (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) : ℝ :=
  spaceOne ((blockSplit 1 _ x).1)

/-- Outer clock block. -/
def layOuter (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) : ℝ :=
  spaceOne ((blockSplit 1 _ (blockSplit 1 _ x).2).1)

/-- Action parameter block. -/
def layAction (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) : ℝ :=
  spaceOne ((blockSplit 1 _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).1)

/-- Slow profile block. -/
def laySlow (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) : Space s :=
  (blockSplit s _ (blockSplit 1 _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).1

/-- Left charge block. -/
def layLeft (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) : Space e :=
  (blockSplit e _
    (blockSplit s _ (blockSplit 1 _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).2).1

/-- Right charge block. -/
def layRight (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) : Space h :=
  (blockSplit h _
    (blockSplit e _
      (blockSplit s _ (blockSplit 1 _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).2).2).1

/-- State input block. -/
def layState (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) : ℝ :=
  spaceOne ((blockSplit 1 _
    (blockSplit h _
      (blockSplit e _
        (blockSplit s _ (blockSplit 1 _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).2).2).2).1)

/-- Ordinary parameter block. -/
def layParam (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) : Space p :=
  (blockSplit 1 _
    (blockSplit h _
      (blockSplit e _
        (blockSplit s _ (blockSplit 1 _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).2).2).2).2

theorem lay_fst_add (m n : ℕ) (x y : Space (m + n)) :
    (blockSplit m n (x + y)).1 = (blockSplit m n x).1 + (blockSplit m n y).1 :=
  rfl

theorem lay_snd_add (m n : ℕ) (x y : Space (m + n)) :
    (blockSplit m n (x + y)).2 = (blockSplit m n x).2 + (blockSplit m n y).2 :=
  rfl

theorem lay_fst_smul (m n : ℕ) (c : ℝ) (x : Space (m + n)) :
    (blockSplit m n (c • x)).1 = c • (blockSplit m n x).1 :=
  rfl

theorem lay_snd_smul (m n : ℕ) (c : ℝ) (x : Space (m + n)) :
    (blockSplit m n (c • x)).2 = c • (blockSplit m n x).2 :=
  rfl

/-- The additive layout equivalence (plain linear form). -/
def additiveLayoutLin (s e h p : ℕ) :
    Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) ≃ₗ[ℝ]
      AdditiveBArguments s e h p where
  toFun x := (layClock s e h p x, layOuter s e h p x, layAction s e h p x,
    laySlow s e h p x, layLeft s e h p x, layRight s e h p x,
    layState s e h p x, layParam s e h p x)
  invFun v := Fin.append (spaceOne.symm v.1)
    (Fin.append (spaceOne.symm v.2.1)
      (Fin.append (spaceOne.symm v.2.2.1)
        (Fin.append v.2.2.2.1
          (Fin.append v.2.2.2.2.1
            (Fin.append v.2.2.2.2.2.1
              (Fin.append (spaceOne.symm v.2.2.2.2.2.2.1) v.2.2.2.2.2.2.2))))))
  left_inv := by
    intro x
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have hi : i = 0 := Subsingleton.elim _ _
      simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
        layParam, Fin.append_left, Fin.append_right, hi]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have hi : i = 0 := Subsingleton.elim _ _
        simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
          layParam, Fin.append_left, Fin.append_right, hi]
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · have hi : i = 0 := Subsingleton.elim _ _
          simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
            layParam, Fin.append_left, Fin.append_right, hi]
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
              layParam, Fin.append_left, Fin.append_right]
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
            · simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
                layParam, Fin.append_left, Fin.append_right]
            · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
              · simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
                  layParam, Fin.append_left, Fin.append_right]
              · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
                · have hi : i = 0 := Subsingleton.elim _ _
                  simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
                    layParam, Fin.append_left, Fin.append_right, hi]
                · simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
                    layParam, Fin.append_left, Fin.append_right]
  right_inv := by
    rintro ⟨q, Q, dl, ch, E, H, z, et⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))))
    all_goals simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
      layParam, Fin.append_left, Fin.append_right, LinearEquiv.apply_symm_apply]
  map_add' := by
    intro x y
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))))
    all_goals simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
      layParam, lay_fst_add, lay_snd_add, map_add]
  map_smul' := by
    intro c x
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))))
    all_goals simp [layClock, layOuter, layAction, laySlow, layLeft, layRight, layState,
      layParam, lay_fst_smul, lay_snd_smul, map_smul]

/-- The additive layout as a continuous equivalence, for kernel certificates. -/
def additiveLayout (s e h p : ℕ) :
    Space (1 + (1 + (1 + (s + (e + (h + (1 + p))))))) ≃L[ℝ]
      AdditiveBArguments s e h p :=
  (additiveLayoutLin s e h p).toContinuousLinearEquiv

/-- The layout computes the projections. -/
theorem additiveLayout_clock (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :
    (additiveLayout s e h p x).1 = layClock s e h p x :=
  rfl

theorem additiveLayout_outer (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :
    (additiveLayout s e h p x).2.1 = layOuter s e h p x :=
  rfl

theorem additiveLayout_action (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :
    (additiveLayout s e h p x).2.2.1 = layAction s e h p x :=
  rfl

theorem additiveLayout_slow (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :
    (additiveLayout s e h p x).2.2.2.1 = laySlow s e h p x :=
  rfl

theorem additiveLayout_left (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :
    (additiveLayout s e h p x).2.2.2.2.1 = layLeft s e h p x :=
  rfl

theorem additiveLayout_right (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :
    (additiveLayout s e h p x).2.2.2.2.2.1 = layRight s e h p x :=
  rfl

theorem additiveLayout_state (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :
    (additiveLayout s e h p x).2.2.2.2.2.2.1 = layState s e h p x :=
  rfl

theorem additiveLayout_param (s e h p : ℕ)
    (x : Space (1 + (1 + (1 + (s + (e + (h + (1 + p)))))))) :
    (additiveLayout s e h p x).2.2.2.2.2.2.2 = layParam s e h p x :=
  rfl

/-- All layout projections are continuous (for admitted-domain openness). -/
theorem layClock_cont (s e h p : ℕ) : Continuous (layClock s e h p) :=
  spaceOne.continuous.comp (blockSplit 1 _).continuous.fst

theorem layOuter_cont (s e h p : ℕ) : Continuous (layOuter s e h p) :=
  spaceOne.continuous.comp
    ((blockSplit 1 _).continuous.comp (blockSplit 1 _).continuous.snd).fst

theorem layAction_cont (s e h p : ℕ) : Continuous (layAction s e h p) :=
  spaceOne.continuous.comp
    ((blockSplit 1 _).continuous.comp
      ((blockSplit 1 _).continuous.comp
        (blockSplit 1 _).continuous.snd).snd).fst

theorem laySlow_cont (s e h p : ℕ) : Continuous (laySlow s e h p) :=
  ((blockSplit s _).continuous.comp
    ((blockSplit 1 _).continuous.comp
      ((blockSplit 1 _).continuous.comp
        (blockSplit 1 _).continuous.snd).snd).snd).fst

theorem layLeft_cont (s e h p : ℕ) : Continuous (layLeft s e h p) :=
  ((blockSplit e _).continuous.comp
    ((blockSplit s _).continuous.comp
      ((blockSplit 1 _).continuous.comp
        ((blockSplit 1 _).continuous.comp
          (blockSplit 1 _).continuous.snd).snd).snd).snd).fst

theorem layRight_cont (s e h p : ℕ) : Continuous (layRight s e h p) :=
  ((blockSplit h _).continuous.comp
    ((blockSplit e _).continuous.comp
      ((blockSplit s _).continuous.comp
        ((blockSplit 1 _).continuous.comp
          ((blockSplit 1 _).continuous.comp
            (blockSplit 1 _).continuous.snd).snd).snd).snd).snd).fst

theorem layState_cont (s e h p : ℕ) : Continuous (layState s e h p) :=
  spaceOne.continuous.comp
    ((blockSplit 1 p).continuous.comp
      ((blockSplit h (1 + p)).continuous.comp
        ((blockSplit e (h + (1 + p))).continuous.comp
          ((blockSplit s (e + (h + (1 + p)))).continuous.comp
            ((blockSplit 1 (s + (e + (h + (1 + p))))).continuous.comp
              ((blockSplit 1 (1 + (s + (e + (h + (1 + p)))))).continuous.comp
                (blockSplit 1 (1 + (1 + (s + (e + (h + (1 + p))))))).continuous.snd).snd).snd).snd).snd).snd).fst

theorem layParam_cont (s e h p : ℕ) : Continuous (layParam s e h p) :=
  ((blockSplit 1 p).continuous.comp
    ((blockSplit h (1 + p)).continuous.comp
      ((blockSplit e (h + (1 + p))).continuous.comp
        ((blockSplit s (e + (h + (1 + p)))).continuous.comp
          ((blockSplit 1 (s + (e + (h + (1 + p))))).continuous.comp
            ((blockSplit 1 (1 + (s + (e + (h + (1 + p)))))).continuous.comp
              (blockSplit 1 (1 + (1 + (s + (e + (h + (1 + p))))))).continuous.snd).snd).snd).snd).snd).snd).snd

/-- All layout projections are analytic (for margins, inputs and endpoints). -/
theorem layClock_analytic (s e h p : ℕ) (t : Set _) :
    AnalyticOnNhd ℝ (layClock s e h p) t := by
  intro x _
  exact (spaceOne.analyticAt _).comp
    (analyticAt_fst.comp ((blockSplit 1 _).analyticAt x))

theorem layOuter_analytic (s e h p : ℕ) (t : Set _) :
    AnalyticOnNhd ℝ (layOuter s e h p) t := by
  intro x _
  have h0 : AnalyticAt ℝ (⇑(blockSplit 1 _)) x :=
    (blockSplit 1 _).analyticAt x
  have h1 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)) x :=
    analyticAt_snd.comp h0
  have h2 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))) x :=
    ((blockSplit 1 _).analyticAt _).comp h1
  have h3 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.fst) ∘
      (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))) x :=
    analyticAt_fst.comp h2
  exact (spaceOne.analyticAt _).comp h3

theorem layAction_analytic (s e h p : ℕ) (t : Set _) :
    AnalyticOnNhd ℝ (layAction s e h p) t := by
  intro x _
  have h0 : AnalyticAt ℝ (⇑(blockSplit 1 _)) x :=
    (blockSplit 1 _).analyticAt x
  have h1 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)) x :=
    analyticAt_snd.comp h0
  have h2 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))) x :=
    ((blockSplit 1 _).analyticAt _).comp h1
  have h3 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))) x :=
    analyticAt_snd.comp h2
  have h4 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))) x :=
    ((blockSplit 1 _).analyticAt _).comp h3
  have h5 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.fst) ∘
      (⇑(blockSplit 1 _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))) x :=
    analyticAt_fst.comp h4
  exact (spaceOne.analyticAt _).comp h5

theorem laySlow_analytic (s e h p : ℕ) (t : Set _) :
    AnalyticOnNhd ℝ (laySlow s e h p) t := by
  intro x _
  have h0 : AnalyticAt ℝ (⇑(blockSplit 1 _)) x :=
    (blockSplit 1 _).analyticAt x
  have h1 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)) x :=
    analyticAt_snd.comp h0
  have h2 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))) x :=
    ((blockSplit 1 _).analyticAt _).comp h1
  have h3 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))) x :=
    analyticAt_snd.comp h2
  have h4 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))) x :=
    ((blockSplit 1 _).analyticAt _).comp h3
  have h5 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))) x :=
    analyticAt_snd.comp h4
  have h6 : AnalyticAt ℝ (⇑(blockSplit s _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘
          ((fun p : Space 1 × Space _ => p.snd) ∘
            (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))) x :=
    ((blockSplit s _).analyticAt _).comp h5
  have h7 : AnalyticAt ℝ ((fun p : Space s × Space _ => p.fst) ∘
      (⇑(blockSplit s _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘
            ((fun p : Space 1 × Space _ => p.snd) ∘
              (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))) x :=
    analyticAt_fst.comp h6
  exact h7

theorem layLeft_analytic (s e h p : ℕ) (t : Set _) :
    AnalyticOnNhd ℝ (layLeft s e h p) t := by
  intro x _
  have h0 : AnalyticAt ℝ (⇑(blockSplit 1 _)) x :=
    (blockSplit 1 _).analyticAt x
  have h1 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)) x :=
    analyticAt_snd.comp h0
  have h2 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))) x :=
    ((blockSplit 1 _).analyticAt _).comp h1
  have h3 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))) x :=
    analyticAt_snd.comp h2
  have h4 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))) x :=
    ((blockSplit 1 _).analyticAt _).comp h3
  have h5 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))) x :=
    analyticAt_snd.comp h4
  have h6 : AnalyticAt ℝ (⇑(blockSplit s _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘
          ((fun p : Space 1 × Space _ => p.snd) ∘
            (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))) x :=
    ((blockSplit s _).analyticAt _).comp h5
  have h7 : AnalyticAt ℝ ((fun p : Space s × Space _ => p.snd) ∘
      (⇑(blockSplit s _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘
            ((fun p : Space 1 × Space _ => p.snd) ∘
              (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))) x :=
    analyticAt_snd.comp h6
  have h8 : AnalyticAt ℝ (⇑(blockSplit e _) ∘
      ((fun p : Space s × Space _ => p.snd) ∘
        (⇑(blockSplit s _) ∘
          ((fun p : Space 1 × Space _ => p.snd) ∘
            (⇑(blockSplit 1 _) ∘
              ((fun p : Space 1 × Space _ => p.snd) ∘
                (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))))) x :=
    ((blockSplit e _).analyticAt _).comp h7
  have h9 : AnalyticAt ℝ ((fun p : Space e × Space _ => p.fst) ∘
      (⇑(blockSplit e _) ∘
        ((fun p : Space s × Space _ => p.snd) ∘
          (⇑(blockSplit s _) ∘
            ((fun p : Space 1 × Space _ => p.snd) ∘
              (⇑(blockSplit 1 _) ∘
                ((fun p : Space 1 × Space _ => p.snd) ∘
                  (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))))) x :=
    analyticAt_fst.comp h8
  exact h9

theorem layRight_analytic (s e h p : ℕ) (t : Set _) :
    AnalyticOnNhd ℝ (layRight s e h p) t := by
  intro x _
  have h0 : AnalyticAt ℝ (⇑(blockSplit 1 _)) x :=
    (blockSplit 1 _).analyticAt x
  have h1 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)) x :=
    analyticAt_snd.comp h0
  have h2 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))) x :=
    ((blockSplit 1 _).analyticAt _).comp h1
  have h3 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))) x :=
    analyticAt_snd.comp h2
  have h4 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))) x :=
    ((blockSplit 1 _).analyticAt _).comp h3
  have h5 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))) x :=
    analyticAt_snd.comp h4
  have h6 : AnalyticAt ℝ (⇑(blockSplit s _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘
          ((fun p : Space 1 × Space _ => p.snd) ∘
            (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))) x :=
    ((blockSplit s _).analyticAt _).comp h5
  have h7 : AnalyticAt ℝ ((fun p : Space s × Space _ => p.snd) ∘
      (⇑(blockSplit s _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘
            ((fun p : Space 1 × Space _ => p.snd) ∘
              (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))) x :=
    analyticAt_snd.comp h6
  have h8 : AnalyticAt ℝ (⇑(blockSplit e _) ∘
      ((fun p : Space s × Space _ => p.snd) ∘
        (⇑(blockSplit s _) ∘
          ((fun p : Space 1 × Space _ => p.snd) ∘
            (⇑(blockSplit 1 _) ∘
              ((fun p : Space 1 × Space _ => p.snd) ∘
                (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))))) x :=
    ((blockSplit e _).analyticAt _).comp h7
  have h9 : AnalyticAt ℝ ((fun p : Space e × Space _ => p.snd) ∘
      (⇑(blockSplit e _) ∘
        ((fun p : Space s × Space _ => p.snd) ∘
          (⇑(blockSplit s _) ∘
            ((fun p : Space 1 × Space _ => p.snd) ∘
              (⇑(blockSplit 1 _) ∘
                ((fun p : Space 1 × Space _ => p.snd) ∘
                  (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))))) x :=
    analyticAt_snd.comp h8
  have h10 : AnalyticAt ℝ (⇑(blockSplit h _) ∘
      ((fun p : Space e × Space _ => p.snd) ∘
        (⇑(blockSplit e _) ∘
          ((fun p : Space s × Space _ => p.snd) ∘
            (⇑(blockSplit s _) ∘
              ((fun p : Space 1 × Space _ => p.snd) ∘
                (⇑(blockSplit 1 _) ∘
                  ((fun p : Space 1 × Space _ => p.snd) ∘
                    (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))))))) x :=
    ((blockSplit h _).analyticAt _).comp h9
  have h11 : AnalyticAt ℝ ((fun p : Space h × Space _ => p.fst) ∘
      (⇑(blockSplit h _) ∘
        ((fun p : Space e × Space _ => p.snd) ∘
          (⇑(blockSplit e _) ∘
            ((fun p : Space s × Space _ => p.snd) ∘
              (⇑(blockSplit s _) ∘
                ((fun p : Space 1 × Space _ => p.snd) ∘
                  (⇑(blockSplit 1 _) ∘
                    ((fun p : Space 1 × Space _ => p.snd) ∘
                      (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))))))) x :=
    analyticAt_fst.comp h10
  exact h11

theorem layState_analytic (s e h p : ℕ) (t : Set _) :
    AnalyticOnNhd ℝ (layState s e h p) t := by
  intro x _
  have h0 : AnalyticAt ℝ (⇑(blockSplit 1 _)) x :=
    (blockSplit 1 _).analyticAt x
  have h1 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)) x :=
    analyticAt_snd.comp h0
  have h2 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))) x :=
    ((blockSplit 1 _).analyticAt _).comp h1
  have h3 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))) x :=
    analyticAt_snd.comp h2
  have h4 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))) x :=
    ((blockSplit 1 _).analyticAt _).comp h3
  have h5 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))) x :=
    analyticAt_snd.comp h4
  have h6 : AnalyticAt ℝ (⇑(blockSplit s _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘
          ((fun p : Space 1 × Space _ => p.snd) ∘
            (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))) x :=
    ((blockSplit s _).analyticAt _).comp h5
  have h7 : AnalyticAt ℝ ((fun p : Space s × Space _ => p.snd) ∘
      (⇑(blockSplit s _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘
            ((fun p : Space 1 × Space _ => p.snd) ∘
              (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))) x :=
    analyticAt_snd.comp h6
  have h8 : AnalyticAt ℝ (⇑(blockSplit e _) ∘
      ((fun p : Space s × Space _ => p.snd) ∘
        (⇑(blockSplit s _) ∘
          ((fun p : Space 1 × Space _ => p.snd) ∘
            (⇑(blockSplit 1 _) ∘
              ((fun p : Space 1 × Space _ => p.snd) ∘
                (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))))) x :=
    ((blockSplit e _).analyticAt _).comp h7
  have h9 : AnalyticAt ℝ ((fun p : Space e × Space _ => p.snd) ∘
      (⇑(blockSplit e _) ∘
        ((fun p : Space s × Space _ => p.snd) ∘
          (⇑(blockSplit s _) ∘
            ((fun p : Space 1 × Space _ => p.snd) ∘
              (⇑(blockSplit 1 _) ∘
                ((fun p : Space 1 × Space _ => p.snd) ∘
                  (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))))) x :=
    analyticAt_snd.comp h8
  have h10 : AnalyticAt ℝ (⇑(blockSplit h _) ∘
      ((fun p : Space e × Space _ => p.snd) ∘
        (⇑(blockSplit e _) ∘
          ((fun p : Space s × Space _ => p.snd) ∘
            (⇑(blockSplit s _) ∘
              ((fun p : Space 1 × Space _ => p.snd) ∘
                (⇑(blockSplit 1 _) ∘
                  ((fun p : Space 1 × Space _ => p.snd) ∘
                    (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))))))) x :=
    ((blockSplit h _).analyticAt _).comp h9
  have h11 : AnalyticAt ℝ ((fun p : Space h × Space _ => p.snd) ∘
      (⇑(blockSplit h _) ∘
        ((fun p : Space e × Space _ => p.snd) ∘
          (⇑(blockSplit e _) ∘
            ((fun p : Space s × Space _ => p.snd) ∘
              (⇑(blockSplit s _) ∘
                ((fun p : Space 1 × Space _ => p.snd) ∘
                  (⇑(blockSplit 1 _) ∘
                    ((fun p : Space 1 × Space _ => p.snd) ∘
                      (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))))))) x :=
    analyticAt_snd.comp h10
  have h12 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space h × Space _ => p.snd) ∘
        (⇑(blockSplit h _) ∘
          ((fun p : Space e × Space _ => p.snd) ∘
            (⇑(blockSplit e _) ∘
              ((fun p : Space s × Space _ => p.snd) ∘
                (⇑(blockSplit s _) ∘
                  ((fun p : Space 1 × Space _ => p.snd) ∘
                    (⇑(blockSplit 1 _) ∘
                      ((fun p : Space 1 × Space _ => p.snd) ∘
                        (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))))))))) x :=
    ((blockSplit 1 _).analyticAt _).comp h11
  have h13 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.fst) ∘
      (⇑(blockSplit 1 _) ∘
        ((fun p : Space h × Space _ => p.snd) ∘
          (⇑(blockSplit h _) ∘
            ((fun p : Space e × Space _ => p.snd) ∘
              (⇑(blockSplit e _) ∘
                ((fun p : Space s × Space _ => p.snd) ∘
                  (⇑(blockSplit s _) ∘
                    ((fun p : Space 1 × Space _ => p.snd) ∘
                      (⇑(blockSplit 1 _) ∘
                        ((fun p : Space 1 × Space _ => p.snd) ∘
                          (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))))))))) x :=
    analyticAt_fst.comp h12
  exact (spaceOne.analyticAt _).comp h13

theorem layParam_analytic (s e h p : ℕ) (t : Set _) :
    AnalyticOnNhd ℝ (layParam s e h p) t := by
  intro x _
  have h0 : AnalyticAt ℝ (⇑(blockSplit 1 _)) x :=
    (blockSplit 1 _).analyticAt x
  have h1 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)) x :=
    analyticAt_snd.comp h0
  have h2 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))) x :=
    ((blockSplit 1 _).analyticAt _).comp h1
  have h3 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))) x :=
    analyticAt_snd.comp h2
  have h4 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))) x :=
    ((blockSplit 1 _).analyticAt _).comp h3
  have h5 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))) x :=
    analyticAt_snd.comp h4
  have h6 : AnalyticAt ℝ (⇑(blockSplit s _) ∘
      ((fun p : Space 1 × Space _ => p.snd) ∘
        (⇑(blockSplit 1 _) ∘
          ((fun p : Space 1 × Space _ => p.snd) ∘
            (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))) x :=
    ((blockSplit s _).analyticAt _).comp h5
  have h7 : AnalyticAt ℝ ((fun p : Space s × Space _ => p.snd) ∘
      (⇑(blockSplit s _) ∘
        ((fun p : Space 1 × Space _ => p.snd) ∘
          (⇑(blockSplit 1 _) ∘
            ((fun p : Space 1 × Space _ => p.snd) ∘
              (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))) x :=
    analyticAt_snd.comp h6
  have h8 : AnalyticAt ℝ (⇑(blockSplit e _) ∘
      ((fun p : Space s × Space _ => p.snd) ∘
        (⇑(blockSplit s _) ∘
          ((fun p : Space 1 × Space _ => p.snd) ∘
            (⇑(blockSplit 1 _) ∘
              ((fun p : Space 1 × Space _ => p.snd) ∘
                (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))))) x :=
    ((blockSplit e _).analyticAt _).comp h7
  have h9 : AnalyticAt ℝ ((fun p : Space e × Space _ => p.snd) ∘
      (⇑(blockSplit e _) ∘
        ((fun p : Space s × Space _ => p.snd) ∘
          (⇑(blockSplit s _) ∘
            ((fun p : Space 1 × Space _ => p.snd) ∘
              (⇑(blockSplit 1 _) ∘
                ((fun p : Space 1 × Space _ => p.snd) ∘
                  (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))))) x :=
    analyticAt_snd.comp h8
  have h10 : AnalyticAt ℝ (⇑(blockSplit h _) ∘
      ((fun p : Space e × Space _ => p.snd) ∘
        (⇑(blockSplit e _) ∘
          ((fun p : Space s × Space _ => p.snd) ∘
            (⇑(blockSplit s _) ∘
              ((fun p : Space 1 × Space _ => p.snd) ∘
                (⇑(blockSplit 1 _) ∘
                  ((fun p : Space 1 × Space _ => p.snd) ∘
                    (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))))))) x :=
    ((blockSplit h _).analyticAt _).comp h9
  have h11 : AnalyticAt ℝ ((fun p : Space h × Space _ => p.snd) ∘
      (⇑(blockSplit h _) ∘
        ((fun p : Space e × Space _ => p.snd) ∘
          (⇑(blockSplit e _) ∘
            ((fun p : Space s × Space _ => p.snd) ∘
              (⇑(blockSplit s _) ∘
                ((fun p : Space 1 × Space _ => p.snd) ∘
                  (⇑(blockSplit 1 _) ∘
                    ((fun p : Space 1 × Space _ => p.snd) ∘
                      (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))))))) x :=
    analyticAt_snd.comp h10
  have h12 : AnalyticAt ℝ (⇑(blockSplit 1 _) ∘
      ((fun p : Space h × Space _ => p.snd) ∘
        (⇑(blockSplit h _) ∘
          ((fun p : Space e × Space _ => p.snd) ∘
            (⇑(blockSplit e _) ∘
              ((fun p : Space s × Space _ => p.snd) ∘
                (⇑(blockSplit s _) ∘
                  ((fun p : Space 1 × Space _ => p.snd) ∘
                    (⇑(blockSplit 1 _) ∘
                      ((fun p : Space 1 × Space _ => p.snd) ∘
                        (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _))))))))))))) x :=
    ((blockSplit 1 _).analyticAt _).comp h11
  have h13 : AnalyticAt ℝ ((fun p : Space 1 × Space _ => p.snd) ∘
      (⇑(blockSplit 1 _) ∘
        ((fun p : Space h × Space _ => p.snd) ∘
          (⇑(blockSplit h _) ∘
            ((fun p : Space e × Space _ => p.snd) ∘
              (⇑(blockSplit e _) ∘
                ((fun p : Space s × Space _ => p.snd) ∘
                  (⇑(blockSplit s _) ∘
                    ((fun p : Space 1 × Space _ => p.snd) ∘
                      (⇑(blockSplit 1 _) ∘
                        ((fun p : Space 1 × Space _ => p.snd) ∘
                          (⇑(blockSplit 1 _) ∘ ((fun p : Space 1 × Space _ => p.snd) ∘ ⇑(blockSplit 1 _)))))))))))))) x :=
    analyticAt_snd.comp h12
  exact h13

end Hilbert16.PowerAnnuli

#print axioms Hilbert16.PowerAnnuli.additiveLayoutLin
#print axioms Hilbert16.PowerAnnuli.additiveLayout
#print axioms Hilbert16.PowerAnnuli.additiveLayout_outer
#print axioms Hilbert16.PowerAnnuli.additiveLayout_action
#print axioms Hilbert16.PowerAnnuli.additiveLayout_slow
#print axioms Hilbert16.PowerAnnuli.additiveLayout_left
#print axioms Hilbert16.PowerAnnuli.additiveLayout_right
#print axioms Hilbert16.PowerAnnuli.additiveLayout_state
#print axioms Hilbert16.PowerAnnuli.layClock_analytic
#print axioms Hilbert16.PowerAnnuli.layOuter_analytic
#print axioms Hilbert16.PowerAnnuli.layAction_analytic
#print axioms Hilbert16.PowerAnnuli.laySlow_analytic
#print axioms Hilbert16.PowerAnnuli.layLeft_analytic
#print axioms Hilbert16.PowerAnnuli.layRight_analytic
#print axioms Hilbert16.PowerAnnuli.layState_analytic
#print axioms Hilbert16.PowerAnnuli.layParam_analytic
