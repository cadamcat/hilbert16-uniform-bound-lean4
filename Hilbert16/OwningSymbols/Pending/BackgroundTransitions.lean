import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.BackgroundEval
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootEvaluation
/-!
# Transitions of a background tail

Source: 03-separation.tex:132–147; 04-calculus.tex:101–109,141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A representative transports along an equality of lifted functions, keeping
its tag, its domain and its values. -/
private theorem transportRepresentative {d : ℕ} {g g' : LiftedFunction Tag d}
    (h : g = g') {W : Set (ComplexSpace d)} {r : g.Representative}
    (hdom : W ⊆ g.domain r) :
    ∃ r' : g'.Representative, W ⊆ g'.domain r' ∧ g'.tag r' = g.tag r ∧
      Set.EqOn (g'.value r') (g.value r) W := by
  cases h
  exact ⟨r, hdom, rfl, fun _ _ => rfl⟩

/-- The background atom is an atom of the background transition. -/
private theorem mem_atoms_backgroundTransition_parent {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) :
    PacketAtom.background (C := C) sign j l ∈
      (PacketFormula.backgroundTransition (C := C) l sign j terms).atoms := by
  simp [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, Hilbert16.PacketCalculus.formula_sum_atoms]

/-- Every retained zero-child background raw is an atom of the background
transition. -/
private theorem mem_atoms_backgroundTransition_child {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) (a : ℝ) (ha : a ∈ terms) :
    PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j 0 a) ∈
      (PacketFormula.backgroundTransition (C := C) l sign j terms).atoms := by
  simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff, false_or,
    Hilbert16.PacketCalculus.formula_sum_atoms]
  exact Or.inr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, by simp [PacketFormula.atoms]⟩

/-- The current logarithm is an atom of the background transition. -/
private theorem mem_atoms_backgroundTransition_log {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ) (a : ℝ) (ha : a ∈ terms) :
    PacketAtom.logarithm (C := C) sign j j ∈
      (PacketFormula.backgroundTransition (C := C) l sign j terms).atoms := by
  simp only [PacketFormula.backgroundTransition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff, false_or,
    Hilbert16.PacketCalculus.formula_sum_atoms]
  exact Or.inr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, by simp [PacketFormula.atoms]⟩

/-- The background-raw atom is an atom of the background label transition. -/
private theorem mem_atoms_backgroundLabelTransition_parent {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ) :
    PacketAtom.backgroundRaw (C := C) l sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).atoms := by
  simp [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, Hilbert16.PacketCalculus.formula_sum_atoms]

/-- Every retained child background raw is an atom of the background label
transition. -/
private theorem mem_atoms_backgroundLabelTransition_child {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (a : ℝ) (ha : a ∈ terms) :
    PacketAtom.backgroundRaw (C := C) l sign (PacketLabel.child j α a) ∈
      (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).atoms := by
  simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff, false_or,
    Hilbert16.PacketCalculus.formula_sum_atoms]
  exact Or.inr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, by simp [PacketFormula.atoms]⟩

/-- The current logarithm is an atom of the background label transition. -/
private theorem mem_atoms_backgroundLabelTransition_log {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (a : ℝ) (ha : a ∈ terms) :
    PacketAtom.logarithm (C := C) sign j j ∈
      (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).atoms := by
  simp only [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, List.mem_append, List.mem_singleton, List.mem_nil_iff, false_or,
    Hilbert16.PacketCalculus.formula_sum_atoms]
  exact Or.inr ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, by simp [PacketFormula.atoms]⟩

/-- Pointwise value of a background label transition. -/
private theorem eval_backgroundLabelTransition {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundLabelTransition l sign j α terms).eval v x =
      v (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) x +
        (-1 : ℂ) * List.sum (terms.map (fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.backgroundRaw l sign (PacketLabel.child j α a)) x)) := by
  unfold PacketFormula.backgroundLabelTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval]
  refine congrArg
    (fun t => v (PacketAtom.backgroundRaw l sign ⟨j.castSucc, α⟩) x + (-1 : ℂ) * t) ?_
  rw [Hilbert16.PacketCalculus.formula_sum_eval]
  simp only [List.map_map]
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro a _
  simp [PacketFormula.eval]

/-- Pointwise value of a background transition. -/
private theorem eval_backgroundTransition {C : PacketCore Tag F n b}
    (l : Fin m) (sign : Bool) (j : Fin m) (terms : List ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.backgroundTransition l sign j terms).eval v x =
      v (PacketAtom.background sign j l) x +
        (-1 : ℂ) * List.sum (terms.map (fun a : ℝ =>
          Complex.exp ((-(a : ℂ)) * Complex.exp (v (PacketAtom.logarithm sign j j) x)) *
            v (PacketAtom.backgroundRaw l sign (PacketLabel.child j 0 a)) x)) := by
  unfold PacketFormula.backgroundTransition PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval]
  refine congrArg
    (fun t => v (PacketAtom.background sign j l) x + (-1 : ℂ) * t) ?_
  rw [Hilbert16.PacketCalculus.formula_sum_eval]
  simp only [List.map_map]
  refine congrArg List.sum ?_
  refine List.map_congr_left ?_
  intro a _
  simp [PacketFormula.eval]

/-- Every demanded transition of the background tail, at the packet's threshold and
constant. Source: 03-separation.tex:132–147; 04-calculus.tex:101–109,141–158. -/
theorem backgroundTransitions (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    (W : PacketRequest m n k b) (hW : (backgroundDemand l p π R).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) :
    Nonempty (∀ t ∈ (backgroundDemand l p π R).transitions,
      TailTransitionOn (backgroundDemand l p π R) (restrictedAtlas C l p π) A E
        (fun a => backgroundEval C l p π R hR W hW (A.test a) (E a)) t
        B.threshold B.constant) := by
  classical
  refine ⟨fun t ht => ?_⟩
  rcases t with ⟨sign, band, pv, budget⟩
  have htR : (⟨sign, band, pv, budget⟩ : TransitionRequest m) ∈ R.transitions := by
    simpa only [backgroundDemand, tailRequested] using ht
  have htW : (⟨sign, band, pv, budget⟩ : TransitionRequest m) ∈ W.transitions :=
    hW.2.2.2.2.2.2.1 _ ht
  have huse : transitionBackgroundUse l (⟨sign, band, pv, budget⟩ : TransitionRequest m) ∈
      (backgroundDemand l p π R).domainUses := by
    exact (mem_backgroundDemand_uses l p π R _).mpr (Or.inr (List.mem_append_right _
      (List.mem_map_of_mem htR)))
  have hreqW : RequestedBackgroundTransition W l sign band pv ⟨sign, band, pv, budget⟩ :=
    ⟨⟨rfl, rfl⟩, transitionBackgroundUse l (⟨sign, band, pv, budget⟩ : TransitionRequest m),
      hW.2.2.2.1 _ huse, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  have hb : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hp, hpref⟩ := hR.2 (⟨sign, band, pv, budget⟩ : TransitionRequest m) htR
  have hpval : p.val ≤ band.val := hp
  have hprefix : ∀ a : ℝ, p.val ≤ (PacketLabel.child band pv a).1.val :=
    fun a => hpval.trans (Nat.le_succ band.val)
  have hpre : UnderPrefix p π ⟨band.castSucc, pv⟩ :=
    ⟨hp, fun j => hpref ⟨j.val, lt_of_lt_of_le j.isLt hp⟩ j.isLt⟩
  have hpreChild : ∀ a : ℝ, UnderPrefix p π (PacketLabel.child band pv a) := by
    intro a
    refine ⟨hprefix a, fun j => ?_⟩
    have hlt : j.val < band.val := lt_of_lt_of_le j.isLt hpval
    show (Fin.snoc pv a : Fin (band.val + 1) → ℝ)
      ⟨j.val, lt_of_lt_of_le j.isLt (hprefix a)⟩ = π j
    have hidx : (⟨j.val, lt_of_lt_of_le j.isLt (hprefix a)⟩ : Fin (band.val + 1))
        = Fin.castSucc (⟨j.val, hlt⟩ : Fin band.val) := rfl
    rw [hidx, Fin.snoc_castSucc]
    exact hpref ⟨j.val, hlt⟩ j.isLt
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset
    (backgroundEval C l p π R hR W hW (A.test i) (E i)).room
  have hchildren : (restrictedAtlas C l p π).tree.children = (C.backgroundAtlas l).tree.children :=
    (restrictedAtlas_spec C l p π).2.2.1
  have hrawEq : ∀ {β : PacketLabel m}, UnderPrefix p π β →
      (restrictedAtlas C l p π).raw sign β = (C.backgroundAtlas l).raw sign β :=
    fun {_} hβ => (restrictedAtlas_spec C l p π).1 sign _ hβ
  by_cases hzero : pv = 0
  · -- The prefix vanishes: the transition is the positive background transition.
    subst hzero
    let U := B.background_transition l sign band
      (⟨sign, band, 0, budget⟩ : TransitionRequest m) htW ⟨rfl, rfl⟩
    have hparEq : C.background sign band l =
        (restrictedAtlas C l p π).raw sign ⟨band.castSucc, (0 : Space band.val)⟩ :=
      (C.background_raw_identity sign band l).trans (hrawEq hpre).symm
    let trunc : PrefixTruncation (restrictedAtlas C l p π).tree sign band
        (0 : Space band.val) budget :=
      { cutoff := U.truncation.cutoff
        deeper := U.truncation.deeper
        terms := U.truncation.terms
        exact_terms := fun a => by
          rw [hchildren]
          exact U.truncation.exact_terms a }
    have htruncTerms : ∀ a ∈ trunc.terms, a < max 0 budget + 1 := by
      intro a ha
      dsimp only [trunc] at ha
      exact U.truncation_terms a ha
    refine ⟨trunc, htruncTerms, fun i word z => (U.evaluation i).jet word z, ?_, ?_⟩
    · intro i z hz
      obtain ⟨Ws, v, hWsopen, hzWs, hrep, _, hjet⟩ := (U.evaluation i).local_formula z
        ⟨orig i sign band .fringe hz.1, (sub_le_sub_left hb _).trans hz.2.1, hz.2.2⟩
      obtain ⟨rP, htagP, hdomP, hvalP⟩ := hrep _
        (mem_atoms_backgroundTransition_parent l sign band _)
      obtain ⟨parent, hparentDom, hparentTag, hparentVal⟩ :=
        transportRepresentative hparEq hdomP
      have hCex : ∀ a : trunc.terms,
          ∃ r' : ((restrictedAtlas C l p π).raw sign
              (PacketLabel.child band (0 : Space band.val) a.val)).Representative,
            Ws ⊆ ((restrictedAtlas C l p π).raw sign
                (PacketLabel.child band (0 : Space band.val) a.val)).domain r' ∧
            ((restrictedAtlas C l p π).raw sign
                (PacketLabel.child band (0 : Space band.val) a.val)).tag r' =
              ((E i).backgroundRaw l sign
                (PacketLabel.child band (0 : Space band.val) a.val)).lift ∧
            Set.EqOn (((restrictedAtlas C l p π).raw sign
                (PacketLabel.child band (0 : Space band.val) a.val)).value r')
              (v (PacketAtom.backgroundRaw l sign
                (PacketLabel.child band (0 : Space band.val) a.val))) Ws := by
        intro a
        obtain ⟨r, htag, hdom, hval⟩ := hrep _
          (mem_atoms_backgroundTransition_child l sign band _ a.val (Finset.mem_toList.mpr a.2))
        obtain ⟨r', hdom', htag', hval'⟩ :=
          transportRepresentative (hrawEq (hpreChild a.val)).symm hdom
        exact ⟨r', hdom', htag'.trans htag, hval'.trans hval.symm⟩
      choose child hchildDom hchildTag hchildVal using hCex
      have hzRoom : z ∈ ((A.test i).geometry.room sign band).domain :=
        (orig i sign band .fringe hz.1).1
      obtain ⟨Wlog, rate, hWlogOpen, hzLog, htagRate, hlogData⟩ :=
        ((E i).logarithm sign band band).locally_represented z hzRoom
      have hzRate : (A.test i).input z ∈ (C.logarithm sign band band).domain rate :=
        (hlogData z ⟨hzLog, hzRoom⟩).1
      refine ⟨Ws ∩ (C.logarithm sign band band).domain rate, parent, child, rate,
        hWsopen.inter ((C.logarithm sign band band).domain_open rate), ⟨hzWs, hzRate⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Set.inter_subset_left.trans hparentDom
      · exact hparentTag.trans (htagP.trans ((E i).background_lift sign band l))
      · intro a
        refine ⟨Set.inter_subset_left.trans (hchildDom a), ?_⟩
        exact (hchildTag a).trans
          (backgroundEval_lift C l p π R hR W hW (A.test i) (E i) sign
            (PacketLabel.child band (0 : Space band.val) a.val) (hpreChild a.val)).symm
      · exact Set.inter_subset_right
      · exact htagRate.trans ((E i).logarithm_lift sign band band)
      · intro word
        rw [hjet word]
        refine (Hilbert16.RootTargets.complexIndependentJet_eqOn word
          (hWsopen.inter ((C.logarithm sign band band).domain_open rate)) ?_
          ⟨hzWs, hzRate⟩).symm
        intro y hy
        dsimp only
        rw [eval_backgroundTransition]
        have hP : ((restrictedAtlas C l p π).raw sign
            ⟨band.castSucc, (0 : Space band.val)⟩).value parent y =
            v (PacketAtom.background sign band l) y :=
          (hparentVal hy.1).trans (hvalP hy.1).symm
        have hS : (∑ a : trunc.terms,
              Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm sign band band).value rate y)) *
                (((restrictedAtlas C l p π).raw sign
                  (PacketLabel.child band (0 : Space band.val) a.val)).value (child a) y))
            = List.sum (U.truncation.terms.toList.map (fun a : ℝ =>
                Complex.exp ((-(a : ℂ)) *
                  Complex.exp (v (PacketAtom.logarithm sign band band) y)) *
                  v (PacketAtom.backgroundRaw l sign
                    (PacketLabel.child band (0 : Space band.val) a)) y)) := by
          rw [Finset.sum_map_toList, ← Finset.sum_attach (s := U.truncation.terms),
            Finset.univ_eq_attach]
          refine Finset.sum_congr rfl ?_
          intro a ha
          obtain ⟨rL, htagL, hdomL, hvalL⟩ := hrep _
            (mem_atoms_backgroundTransition_log l sign band _ a.val (Finset.mem_toList.mpr a.2))
          have hL : (C.logarithm sign band band).value rate y =
              v (PacketAtom.logarithm sign band band) y :=
            (((C.logarithm sign band band).overlap rL rate
              (htagL.trans htagRate.symm)) ⟨hdomL hy.1, hy.2⟩).symm.trans
              (hvalL hy.1).symm
          have hC : (((restrictedAtlas C l p π).raw sign
                (PacketLabel.child band (0 : Space band.val) a.val)).value (child a) y) =
              v (PacketAtom.backgroundRaw l sign
                (PacketLabel.child band (0 : Space band.val) a.val)) y :=
            hchildVal a hy.1
          rw [hL, hC]
        rw [hP, hS]
        ring
    · intro i word hw z hz
      exact U.estimate i word (hW.2.2.1 hw) z
        ⟨orig i sign band .fringe hz.1, (sub_le_sub_left hb _).trans hz.2.1, hz.2.2⟩
  · -- A nonzero prefix: the transition is the background label transition.
    let U := B.background_label_transition l sign band pv
      (⟨sign, band, pv, budget⟩ : TransitionRequest m) htW hzero hreqW
    let trunc : PrefixTruncation (restrictedAtlas C l p π).tree sign band pv budget :=
      { cutoff := U.truncation.cutoff
        deeper := U.truncation.deeper
        terms := U.truncation.terms
        exact_terms := fun a => by
          rw [hchildren]
          exact U.truncation.exact_terms a }
    have htruncTerms : ∀ a ∈ trunc.terms, a < max 0 budget + 1 := by
      intro a ha
      dsimp only [trunc] at ha
      exact U.truncation_terms a ha
    refine ⟨trunc, htruncTerms, fun i word z => (U.evaluation i).jet word z, ?_, ?_⟩
    · intro i z hz
      obtain ⟨Ws, v, hWsopen, hzWs, hrep, _, hjet⟩ := (U.evaluation i).local_formula z
        ⟨orig i sign band .fringe hz.1, (sub_le_sub_left hb _).trans hz.2.1, hz.2.2⟩
      obtain ⟨rP, htagP, hdomP, hvalP⟩ := hrep _
        (mem_atoms_backgroundLabelTransition_parent l sign band pv _)
      obtain ⟨parent, hparentDom, hparentTag, hparentVal⟩ :=
        transportRepresentative (hrawEq hpre).symm hdomP
      have hCex : ∀ a : trunc.terms,
          ∃ r' : ((restrictedAtlas C l p π).raw sign
              (PacketLabel.child band pv a.val)).Representative,
            Ws ⊆ ((restrictedAtlas C l p π).raw sign
                (PacketLabel.child band pv a.val)).domain r' ∧
            ((restrictedAtlas C l p π).raw sign
                (PacketLabel.child band pv a.val)).tag r' =
              ((E i).backgroundRaw l sign (PacketLabel.child band pv a.val)).lift ∧
            Set.EqOn (((restrictedAtlas C l p π).raw sign
                (PacketLabel.child band pv a.val)).value r')
              (v (PacketAtom.backgroundRaw l sign
                (PacketLabel.child band pv a.val))) Ws := by
        intro a
        obtain ⟨r, htag, hdom, hval⟩ := hrep _
          (mem_atoms_backgroundLabelTransition_child l sign band pv _ a.val
            (Finset.mem_toList.mpr a.2))
        obtain ⟨r', hdom', htag', hval'⟩ :=
          transportRepresentative (hrawEq (hpreChild a.val)).symm hdom
        exact ⟨r', hdom', htag'.trans htag, hval'.trans hval.symm⟩
      choose child hchildDom hchildTag hchildVal using hCex
      have hzRoom : z ∈ ((A.test i).geometry.room sign band).domain :=
        (orig i sign band .fringe hz.1).1
      obtain ⟨Wlog, rate, hWlogOpen, hzLog, htagRate, hlogData⟩ :=
        ((E i).logarithm sign band band).locally_represented z hzRoom
      have hzRate : (A.test i).input z ∈ (C.logarithm sign band band).domain rate :=
        (hlogData z ⟨hzLog, hzRoom⟩).1
      refine ⟨Ws ∩ (C.logarithm sign band band).domain rate, parent, child, rate,
        hWsopen.inter ((C.logarithm sign band band).domain_open rate), ⟨hzWs, hzRate⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Set.inter_subset_left.trans hparentDom
      · exact hparentTag.trans (htagP.trans ((E i).backgroundRaw_lift l sign band pv))
      · intro a
        refine ⟨Set.inter_subset_left.trans (hchildDom a), ?_⟩
        exact (hchildTag a).trans
          (backgroundEval_lift C l p π R hR W hW (A.test i) (E i) sign
            (PacketLabel.child band pv a.val) (hpreChild a.val)).symm
      · exact Set.inter_subset_right
      · exact htagRate.trans ((E i).logarithm_lift sign band band)
      · intro word
        rw [hjet word]
        refine (Hilbert16.RootTargets.complexIndependentJet_eqOn word
          (hWsopen.inter ((C.logarithm sign band band).domain_open rate)) ?_
          ⟨hzWs, hzRate⟩).symm
        intro y hy
        dsimp only
        rw [eval_backgroundLabelTransition]
        have hP : ((restrictedAtlas C l p π).raw sign
            ⟨band.castSucc, pv⟩).value parent y =
            v (PacketAtom.backgroundRaw l sign ⟨band.castSucc, pv⟩) y :=
          (hparentVal hy.1).trans (hvalP hy.1).symm
        have hS : (∑ a : trunc.terms,
              Complex.exp (-(a.val : ℂ) *
                Complex.exp ((C.logarithm sign band band).value rate y)) *
                (((restrictedAtlas C l p π).raw sign
                  (PacketLabel.child band pv a.val)).value (child a) y))
            = List.sum (U.truncation.terms.toList.map (fun a : ℝ =>
                Complex.exp ((-(a : ℂ)) *
                  Complex.exp (v (PacketAtom.logarithm sign band band) y)) *
                  v (PacketAtom.backgroundRaw l sign
                    (PacketLabel.child band pv a)) y)) := by
          rw [Finset.sum_map_toList, ← Finset.sum_attach (s := U.truncation.terms),
            Finset.univ_eq_attach]
          refine Finset.sum_congr rfl ?_
          intro a ha
          obtain ⟨rL, htagL, hdomL, hvalL⟩ := hrep _
            (mem_atoms_backgroundLabelTransition_log l sign band pv _ a.val (Finset.mem_toList.mpr a.2))
          have hL : (C.logarithm sign band band).value rate y =
              v (PacketAtom.logarithm sign band band) y :=
            (((C.logarithm sign band band).overlap rL rate
              (htagL.trans htagRate.symm)) ⟨hdomL hy.1, hy.2⟩).symm.trans
              (hvalL hy.1).symm
          have hC : (((restrictedAtlas C l p π).raw sign
                (PacketLabel.child band pv a.val)).value (child a) y) =
              v (PacketAtom.backgroundRaw l sign
                (PacketLabel.child band pv a.val)) y :=
            hchildVal a hy.1
          rw [hL, hC]
        rw [hP, hS]
        ring
    · intro i word hw z hz
      exact U.estimate i word (hW.2.2.1 hw) z
        ⟨orig i sign band .fringe hz.1, (sub_le_sub_left hb _).trans hz.2.1, hz.2.2⟩

end Hilbert16.OwningSymbols
