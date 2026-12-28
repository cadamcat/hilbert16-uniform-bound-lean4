import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
/-! # Good real inputs carried by real sweeps

The good real inputs of an answer of a list are carried by finitely many real sweeps of the chart, with lattices and
owner bands (`CurveSweeps`). At a detuning, an input is good at a column when every sweep is safe there, and good on
the entering window of a band when every sweep owned by that band is safe there; the sweeps of the other bands are not
read on that window. Families join: the good sets of the joined family are the intersections, and the empty family
has every input good. Every slow real curve meets the good sets of a family in this form at every detuning up to one
fixed with the family (`CurveSweeps.exists_columns`).
Source: `02-flags.tex:842–917`; `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A slow real curve at a column is one for every smaller number of jets. -/
theorem RealCurveAt.mono {C : PacketCore Tag F n b} {P : FreePath F} {x : ℝ → Space n} {box : Set (ComplexSpace n)}
    {order order' : ℕ} {M u : ℝ} (h : RealCurveAt C P x box order M u) (le : order' ≤ order) :
    RealCurveAt C P x box order' M u where
  smooth := h.smooth.of_le (by exact_mod_cast le)
  inside := h.inside
  jets a ha ha' := h.jets a ha (ha'.trans le)
  real_room := h.real_room
  background := h.background

/-- The empty family of sweeps. -/
def CurveSweeps.empty (C : PacketCore Tag F n b) : CurveSweeps C Empty where
  value c := Empty.elim c
  owner c := Empty.elim c
  offset c := Empty.elim c
  period c := Empty.elim c
  period_positive c := Empty.elim c
  near := univ
  near_open := isOpen_univ
  near_mem := mem_univ _
  order := 0
  far _ _ _ _ _ _ _ _ :=
    ⟨0, le_rfl, fun _ _ => ⟨⟨[]⟩, fun _ h => absurd h (by simp), fun _ _ _ _ _ _ c => Empty.elim c⟩⟩

/-- The floors and controls of a sweep along a curve with larger floors pass to a larger constant. -/
theorem sweep_controls_mono {X V c c' y y' y'' s r : ℝ} (hc : 0 ≤ c) (le : c ≤ c') (hX : max X 1 ≤ y)
    (hV : max V 1 ≤ y') (curvature : |y'' / y' ^ 2| ≤ c / y) (speed : y' ≤ c * s * r) :
    X ≤ y ∧ V ≤ y' ∧ |y'' / y' ^ 2| ≤ c' / y ∧ y' ≤ c' * s * r := by
  have hy : 0 < y := lt_of_lt_of_le one_pos ((le_max_right X 1).trans hX)
  have hy' : 1 ≤ y' := (le_max_right V 1).trans hV
  have hsr : 0 ≤ s * r := by
    by_contra h
    have h₁ : c * (s * r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (le_of_lt (not_le.mp h))
    have h₂ : y' ≤ c * (s * r) := by rw [← mul_assoc]; exact speed
    linarith
  refine ⟨(le_max_left X 1).trans hX, (le_max_left V 1).trans hV,
    curvature.trans (div_le_div_of_nonneg_right le hy.le), ?_⟩
  calc y' ≤ c * s * r := speed
    _ = c * (s * r) := mul_assoc _ _ _
    _ ≤ c' * (s * r) := mul_le_mul_of_nonneg_right le hsr
    _ = c' * s * r := (mul_assoc _ _ _).symm

/-- Two families of sweeps joined: the neighbourhoods meet, the number of jets is the larger one; along a curve the
constant is the larger one and the threshold the concatenation. -/
def CurveSweeps.append {C : PacketCore Tag F n b} {σ τ : Type} (S : CurveSweeps C σ) (T : CurveSweeps C τ) :
    CurveSweeps C (σ ⊕ τ) where
  value := Sum.elim S.value T.value
  owner := Sum.elim S.owner T.owner
  offset := Sum.elim S.offset T.offset
  period := Sum.elim S.period T.period
  period_positive := by
    rintro (c | c)
    exacts [S.period_positive c, T.period_positive c]
  near := S.near ∩ T.near
  near_open := S.near_open.inter T.near_open
  near_mem := ⟨S.near_mem, T.near_mem⟩
  order := max S.order T.order
  far := by
    intro n₁ b₁ R₁ ι A hjet htaylor htuned box hbox hsub M
    obtain ⟨c₁, hc₁, far₁⟩ := S.far A ((le_max_left _ _).trans hjet) ((le_max_left _ _).trans htaylor) htuned box hbox
      (hsub.trans inter_subset_left) M
    obtain ⟨c₂, hc₂, far₂⟩ := T.far A ((le_max_right _ _).trans hjet) ((le_max_right _ _).trans htaylor) htuned box
      hbox (hsub.trans inter_subset_right) M
    refine ⟨max c₁ c₂, hc₁.trans (le_max_left _ _), fun X V => ?_⟩
    obtain ⟨H₁, common₁, hH₁⟩ := far₁ (max X 1) (max V 1)
    obtain ⟨H₂, common₂, hH₂⟩ := far₂ (max X 1) (max V 1)
    refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, fun e he => ?_, fun i x a L start ready c s t hs ht => ?_⟩
    · rcases List.mem_append.mp he with he | he
      exacts [common₁ e he, common₂ e he]
    · rcases c with c | c
      · obtain ⟨y, hy, hy', data⟩ := hH₁ i x a L start (fun u hu =>
          ⟨((RateThreshold.ready_append H₁ H₂).mp (ready u hu).1).1,
            (ready u hu).2.mono (le_max_left _ _)⟩) c s t hs ht
        refine ⟨y, hy, hy', fun u hu => ?_⟩
        obtain ⟨value, hX, hV, curvature, speed⟩ := data u hu
        exact ⟨value, sweep_controls_mono hc₁ (le_max_left _ _) hX hV curvature speed⟩
      · obtain ⟨y, hy, hy', data⟩ := hH₂ i x a L start (fun u hu =>
          ⟨((RateThreshold.ready_append H₁ H₂).mp (ready u hu).1).2,
            (ready u hu).2.mono (le_max_right _ _)⟩) c s t hs ht
        refine ⟨y, hy, hy', fun u hu => ?_⟩
        obtain ⟨value, hX, hV, curvature, speed⟩ := data u hu
        exact ⟨value, sweep_controls_mono hc₂ (le_max_right _ _) hX hV curvature speed⟩

/-- Good real inputs carried by finitely many real sweeps of a chart, with lattices and owner bands.
Source: `02-flags.tex:842–877`; `03-separation.tex:155–169`. -/
structure GoodSweeps (C : PacketCore Tag F n b) where
  index : Type
  finite : Finite index
  sweeps : CurveSweeps C index

namespace GoodSweeps

variable {C : PacketCore Tag F n b}

/-- The good sets of a family at a detuning: at the column (`none`) every sweep is `2δ`-safe, on the entering window
of band `j` (`some j`) every sweep owned by `j`. -/
def sets (S : GoodSweeps C) (δ : ℝ) : Option (Fin m) → Set (Space (n + k))
  | none => S.sweeps.SafeFor (fun _ => True) δ
  | some j => S.sweeps.SafeFor (fun c => S.sweeps.owner c = j) δ

/-- The empty family: every input is good. -/
def empty (C : PacketCore Tag F n b) : GoodSweeps C := ⟨Empty, inferInstance, CurveSweeps.empty C⟩

/-- Two families joined. -/
def append (S T : GoodSweeps C) : GoodSweeps C where
  index := S.index ⊕ T.index
  finite := by
    have := S.finite
    have := T.finite
    infer_instance
  sweeps := S.sweeps.append T.sweeps

theorem sets_empty (δ : ℝ) (o : Option (Fin m)) : (empty C).sets δ o = univ := by
  ext x
  cases o <;> simp [sets, empty, CurveSweeps.SafeFor]

theorem sets_append (S T : GoodSweeps C) (δ : ℝ) (o : Option (Fin m)) :
    (S.append T).sets δ o = S.sets δ o ∩ T.sets δ o := by
  ext x
  cases o <;> simp [sets, append, CurveSweeps.SafeFor, CurveSweeps.append, Sum.forall]

/-- **Every slow real curve meets the good sets of a family**, band by band, at every detuning up to one fixed with
the family, in every smaller neighbourhood, at every length and window constant.
Source: `03-separation.tex:149–172`; `04-calculus.tex:101–127`. -/
theorem meetsCurves (S : GoodSweeps C) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, δ ≤ δ₀ → ∀ near : Set (ComplexSpace n), near ⊆ S.sweeps.near →
      ∀ length Cw : ℝ, 0 < length → 0 ≤ Cw →
        MeetsCurves C (fun _ => S.sets δ) near S.sweeps.order length Cw := by
  haveI := S.finite
  obtain ⟨δ₀, pos, columns⟩ := S.sweeps.exists_columns
  refine ⟨δ₀, pos, fun δ hδ near sub length Cw hlen hCw => ?_⟩
  intro n₁ b₁ R₁ ι A hjet htaylor htuned box hbox hnear M
  obtain ⟨far, common, hfar⟩ :=
    columns δ hδ length Cw hlen hCw A hjet htaylor htuned box hbox (hnear.trans sub) M
  refine ⟨far, common, fun i x a start ready => ?_⟩
  obtain ⟨u, hu, safe, window⟩ := hfar i x a start ready
  exact ⟨u, hu, ⟨safe, window⟩⟩

end GoodSweeps

#print axioms CurveSweeps.append
#print axioms GoodSweeps.sets_empty
#print axioms GoodSweeps.sets_append
#print axioms GoodSweeps.meetsCurves

end Hilbert16.CleanRoom
