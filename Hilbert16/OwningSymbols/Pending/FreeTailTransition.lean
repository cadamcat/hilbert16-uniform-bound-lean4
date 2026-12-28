import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FreeOwningDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-!
# Transitions of free-node symbol tails

Source: 04-calculus.tex:315–343,356–363.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Independent derivatives of the zero function vanish everywhere. -/
private theorem complexIndependentJet_zero {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      change fderiv ℝ (complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ))) x _ = 0
      rw [ih]
      change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
      rw [fderiv_const_apply]
      rfl

/-- A child prefix vanishes exactly when the prefix and the child coordinate do. -/
private theorem label_child_zero_iff {j : ℕ} (α : Space j) (a : ℝ) :
    (Fin.snoc α a : Space (j + 1)) = 0 ↔ α = 0 ∧ a = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      have h' := congrFun h i.castSucc
      simpa only [Fin.snoc_castSucc, Pi.zero_apply] using h'
    · have h' := congrFun h (Fin.last j)
      simpa only [Fin.snoc_last, Pi.zero_apply] using h'
  · rintro ⟨rfl, rfl⟩
    funext i
    exact Fin.lastCases (by simp) (fun i => by simp) i

/-- Off the owning root, a zero child of a free-node atlas has the parent's constant. -/
private theorem freeChildConst {C : PacketCore Tag F n b}
    {slot : ComplexDerivativeSlot (n + k)} (l : Fin k)
    (V : FreeSymbolAtlas C (F.freeNode l) slot (freeSymbolValue slot l))
    {sign : Bool} {j : Fin m} {α : Space j.val} {a : ℝ} (ha : a = 0)
    (hne : PacketLabel.child j α a ≠ ⟨(F.freeNode l).castSucc, 0⟩)
    (r : (V.atlas.raw sign (PacketLabel.child j α a)).Representative)
    (x : ComplexSpace (n + k)) :
    (V.atlas.raw sign (PacketLabel.child j α a)).value r x =
      if α = 0 then freeSymbolValue slot l else 0 := by
  rw [V.other_value sign (PacketLabel.child j α a) hne r x]
  have hiff : (PacketLabel.child j α a).2 = 0 ↔ α = 0 := by
    rw [PacketLabel.child, label_child_zero_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, ha⟩⟩
  by_cases hα : α = 0
  · have h2 : (PacketLabel.child j α a).2 = 0 := hiff.mpr hα
    simp [h2, hα]
  · have h2 : (PacketLabel.child j α a).2 ≠ 0 := fun h => hα (hiff.mp h)
    simp [h2, hα]

/- Proof sketch. Truncation: `cutoff := max t.budget 0 + 1`, `terms := {0}`
(`V.children`). `remainder := fun _ _ _ => 0`. At a fringe point `z` (a subset of
the room's domain): the rate representative comes from
`((E a).logarithm t.sign t.band t.band).locally_represented` (its tag is
`(E a).lift t.sign t.band` by `logarithm_lift`); the parent is the
`owningDerivative_local_coverage` room (through `V.root`) when the parent label
is `⟨i.castSucc, 0⟩`, else a global representative from `V.other_cover`; the
child `PacketLabel.child t.band t.prefixValues 0` (never `⟨i.castSucc, 0⟩`, its
level is `t.band + 1 > i` by `hib`) uses `V.other_cover`, at the lift of its
evaluation `L`. `W` is the intersection of the
parent and rate domains. There the parent and the child have the same value
(`free_owningDerivativeValue` with `hl`, and `V.other_value`; `Fin.snoc α 0 = 0`
iff `α = 0`) and the weight is `exp 0 = 1`, so the function vanishes on the
open `W` and all its independent jets vanish at `(A.test a).input z`
(`complexIndependentJet_eventuallyEq`, `complexIndependentJet_zero`). The
estimate is `‖0‖ ≤ K * exp _` for `0 ≤ K`. -/
/-- Every transition of a free-node symbol tail is exact.
Source: 04-calculus.tex:315–343,356–363. -/
theorem freeTailTransition_exists {C : PacketCore Tag F n b} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (S : PacketRequest m n k b) {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι)
    (E : ∀ a, PacketEvaluation C (A.test a)) (L : ∀ a, TailEvalOn S V.atlas (E a))
    (t : TransitionRequest m) (hib : i ≤ t.band)
    (H : RateThreshold m) {K : ℝ} (hK : 0 ≤ K) :
    Nonempty (TailTransitionOn S V.atlas A E L t H K) := by
  classical
  subst hl
  obtain ⟨tsign, band, pref, budget⟩ := t
  have hib' : (F.freeNode l).val ≤ band.val := hib
  let trim : PrefixTruncation V.atlas.tree tsign band pref budget :=
    { cutoff := max 0 budget + 1
      deeper := by linarith [le_max_right (0 : ℝ) budget]
      terms := {0}
      exact_terms := by
        intro a
        rw [V.children tsign band pref]
        constructor
        · intro ha
          have ha0 : a = 0 := Finset.mem_singleton.mp ha
          subst ha0
          refine ⟨Set.mem_singleton _, ?_⟩
          linarith [le_max_left (0 : ℝ) budget]
        · rintro ⟨ha, _⟩
          exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp ha) }
  have hterm_zero : ∀ c : trim.terms, c.val = 0 := fun c =>
    Finset.mem_singleton.mp c.property
  letI : Unique trim.terms :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩
      uniq := fun c => Subtype.ext (hterm_zero c) }
  refine ⟨{
    truncation := trim
    truncation_terms := ?_
    remainder := fun _ _ _ => 0
    local_remainder := ?_
    estimate := ?_ }⟩
  · intro a ha
    exact ((trim.exact_terms a).mp ha).2
  · intro tst z hz
    have hzroom : z ∈ ((A.test tst).geometry.room tsign band).domain :=
      ((A.test tst).ownerRegion_onTail_subset (L tst).room tsign band .fringe hz.1).1
    obtain ⟨_Wr, rate, _hWropen, hzWr, hrtag, hrate⟩ :=
      ((E tst).logarithm tsign band band).locally_represented z hzroom
    have hrtag' : (C.logarithm tsign band band).tag rate = (E tst).lift tsign band :=
      hrtag.trans ((E tst).logarithm_lift tsign band band)
    have hrate_mem : (A.test tst).input z ∈ (C.logarithm tsign band band).domain rate :=
      (hrate z ⟨hzWr, hzroom⟩).1
    have hchild_ne : ∀ c : trim.terms,
        PacketLabel.child band pref c.val ≠ (⟨(F.freeNode l).castSucc, 0⟩ : PacketLabel m) := by
      intro c h
      have h1 : (PacketLabel.child band pref c.val).1.val =
          ((F.freeNode l).castSucc).val := congrArg (fun L : PacketLabel m => L.1.val) h
      rw [PacketLabel.child] at h1
      simp only [Fin.val_castSucc] at h1
      omega
    choose child hchild using fun c : trim.terms =>
      V.other_cover tsign (PacketLabel.child band pref c.val) (hchild_ne c)
        ((L tst).raw tsign (PacketLabel.child band pref c.val)).lift
    by_cases hroot : (⟨band.castSucc, pref⟩ : PacketLabel m) =
        ⟨(F.freeNode l).castSucc, 0⟩
    · have hband : band = F.freeNode l := by
        obtain ⟨hidx, _⟩ := Sigma.mk.inj_iff.mp hroot
        exact Fin.castSucc_injective m hidx
      have hpref' : pref = 0 := by
        obtain ⟨hidx, hpref⟩ := Sigma.mk.inj_iff.mp hroot
        have hband' : band = F.freeNode l := Fin.castSucc_injective m hidx
        subst hband'
        exact eq_of_heq hpref
      have hzroom' : z ∈ ((A.test tst).geometry.room tsign (F.freeNode l)).domain := by
        rw [← hband]
        exact hzroom
      obtain ⟨_W₀, room, _hW₀open, hzW₀, hroomtag, hroomcover⟩ :=
        owningDerivative_local_coverage (E tst) tsign (F.freeNode l) slot z hzroom'
      have hroomin : (A.test tst).input z ∈ room.domain := hroomcover z ⟨hzW₀, hzroom'⟩
      rw [hroot, V.root tsign]
      let W : Set (ComplexSpace (n + k)) :=
        (C.logarithm tsign band band).domain rate ∩ room.domain
      have hWopen : IsOpen W :=
        ((C.logarithm tsign band band).domain_open rate).inter room.domain_open
      have hWmem : (A.test tst).input z ∈ W := ⟨hrate_mem, hroomin⟩
      have hzero : ∀ x ∈ W,
          (owningDerivativeFunction C tsign (F.freeNode l) slot).value room x -
            ∑ c : trim.terms,
              Complex.exp (-(c.val : ℂ) *
                Complex.exp ((C.logarithm tsign band band).value rate x)) *
                (V.atlas.raw tsign (PacketLabel.child band pref c.val)).value (child c) x = 0 := by
        intro x hx
        have hparent :
            (owningDerivativeFunction C tsign (F.freeNode l) slot).value room x =
              freeSymbolValue slot l := by
          have hv := free_owningDerivativeValue l room slot x hx.2
          simpa [owningDerivativeFunction, freeSymbolValue] using hv
        have hterm : ∀ c : trim.terms,
            Complex.exp (-(c.val : ℂ) *
              Complex.exp ((C.logarithm tsign band band).value rate x)) *
              (V.atlas.raw tsign (PacketLabel.child band pref c.val)).value (child c) x =
              freeSymbolValue slot l := by
          intro c
          have hc0 : (c.val : ℂ) = 0 := congrArg (fun t : ℝ => (t : ℂ)) (hterm_zero c)
          rw [hc0, neg_zero, zero_mul, Complex.exp_zero, one_mul,
            freeChildConst l V (hterm_zero c) (hchild_ne c) (child c) x, hpref']
          simp
        have hsum : (∑ c : trim.terms,
            Complex.exp (-(c.val : ℂ) *
              Complex.exp ((C.logarithm tsign band band).value rate x)) *
              (V.atlas.raw tsign (PacketLabel.child band pref c.val)).value (child c) x) =
            freeSymbolValue slot l := by
          rw [Fintype.sum_unique]
          exact hterm default
        rw [hparent, hsum, sub_self]
      refine ⟨W, room, child, rate, hWopen, hWmem, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Set.inter_subset_right
      · exact hroomtag.trans (congrArg ((E tst).lift tsign) hband.symm)
      · intro c
        refine ⟨?_, (hchild c).1⟩
        rw [(hchild c).2]
        exact Set.subset_univ _
      · exact Set.inter_subset_left
      · exact hrtag'
      · intro word
        have hfun :
            (fun x =>
              (owningDerivativeFunction C tsign (F.freeNode l) slot).value room x -
                ∑ c : trim.terms,
                  Complex.exp (-(c.val : ℂ) *
                    Complex.exp ((C.logarithm tsign band band).value rate x)) *
                    (V.atlas.raw tsign (PacketLabel.child band pref c.val)).value (child c) x) =ᶠ[𝓝
              ((A.test tst).input z)] (fun _ => (0 : ℂ)) := by
          filter_upwards [hWopen.mem_nhds hWmem] with x hx
          exact hzero x hx
        rw [(complexIndependentJet_eventuallyEq hfun word).self_of_nhds]
        exact (congrFun (complexIndependentJet_zero word) _).symm
    · obtain ⟨parent, hparent_tag, hparent_dom⟩ :=
        V.other_cover tsign ⟨band.castSucc, pref⟩ hroot ((E tst).lift tsign band)
      refine ⟨(C.logarithm tsign band band).domain rate, parent, child, rate,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (C.logarithm tsign band band).domain_open rate
      · exact hrate_mem
      · rw [hparent_dom]
        exact Set.subset_univ _
      · exact hparent_tag
      · intro c
        refine ⟨?_, (hchild c).1⟩
        rw [(hchild c).2]
        exact Set.subset_univ _
      · exact Set.Subset.rfl
      · exact hrtag'
      · intro word
        have hzero :
            (fun x =>
              (V.atlas.raw tsign ⟨band.castSucc, pref⟩).value parent x -
                ∑ c : trim.terms,
                  Complex.exp (-(c.val : ℂ) *
                    Complex.exp ((C.logarithm tsign band band).value rate x)) *
                    (V.atlas.raw tsign (PacketLabel.child band pref c.val)).value (child c) x) =
              fun _ => (0 : ℂ) := by
          funext x
          have hparentx :
              (V.atlas.raw tsign ⟨band.castSucc, pref⟩).value parent x =
                if pref = 0 then freeSymbolValue slot l else 0 :=
            V.other_value tsign ⟨band.castSucc, pref⟩ hroot parent x
          have hterm : ∀ c : trim.terms,
              Complex.exp (-(c.val : ℂ) *
                Complex.exp ((C.logarithm tsign band band).value rate x)) *
                (V.atlas.raw tsign (PacketLabel.child band pref c.val)).value (child c) x =
                if pref = 0 then freeSymbolValue slot l else 0 := by
            intro c
            have hc0 : (c.val : ℂ) = 0 := congrArg (fun t : ℝ => (t : ℂ)) (hterm_zero c)
            rw [hc0, neg_zero, zero_mul, Complex.exp_zero, one_mul]
            exact freeChildConst l V (hterm_zero c) (hchild_ne c) (child c) x
          have hsum :
              (∑ c : trim.terms,
                Complex.exp (-(c.val : ℂ) *
                  Complex.exp ((C.logarithm tsign band band).value rate x)) *
                  (V.atlas.raw tsign (PacketLabel.child band pref c.val)).value (child c) x) =
                if pref = 0 then freeSymbolValue slot l else 0 := by
            rw [Fintype.sum_unique]
            exact hterm default
          rw [hparentx, hsum, sub_self]
        rw [hzero]
        exact (congrFun (complexIndependentJet_zero word) _).symm
  · intro tst word _hword z _hz
    simp only [norm_zero]
    exact mul_nonneg hK (Real.exp_pos _).le

end Hilbert16.OwningSymbols
