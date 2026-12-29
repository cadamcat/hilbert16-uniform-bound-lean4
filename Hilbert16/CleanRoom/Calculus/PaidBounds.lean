import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.OldEstimates
import Hilbert16.CleanRoom.Calculus.SolvedGrowth
/-! # The estimates of an old packet at one point

At a point of a band which lies in no collar of an earlier band, an old packet with differentiated bounds has its requested
raw functions in one form: a representative at the determination of the band, whose derivatives are below the exponential of
the own scale and of the exceptional constant, and whose defects are below the sum of the exponentials of the admitted
cutoff costs. The same holds for the raw functions of its backgrounds and of the owning derivative symbols.
Source: `03-separation.tex:115–205`; `04-calculus.tex:95–127,141–158,356–402`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss
open scoped Topology

/-- A lifted function has a representative at a determination and a point, whose derivatives up to an order lie below a size,
and those of its anti-Cauchy–Riemann derivatives below a mass. Source: `04-calculus.tex:95–127`. -/
def LiftedBound {Tag : Type} {N : ℕ} (g : LiftedFunction Tag N) (L : Tag) (x : ComplexSpace N) (d : ℕ) (size mass : ℝ) : Prop :=
  ∃ r : RepresentativeAt g L x, ∀ w : List (ComplexDerivativeSlot N), w.length ≤ d →
    ‖complexIndependentJet w (g.value r.representative) x‖ ≤ size ∧
      ∀ c, ‖complexIndependentJet w (wirtBar c (g.value r.representative)) x‖ ≤ mass

namespace LiftedBound

variable {Tag : Type} {N : ℕ} {g : LiftedFunction Tag N} {L : Tag} {x : ComplexSpace N} {d d' : ℕ} {size size' mass mass' : ℝ}

theorem mono (h : LiftedBound g L x d size mass) (hd : d' ≤ d) (hs : size ≤ size') (hm : mass ≤ mass') :
    LiftedBound g L x d' size' mass' := by
  obtain ⟨r, bound⟩ := h
  exact ⟨r, fun w hw => ⟨(bound w (hw.trans hd)).1.trans hs, fun c => ((bound w (hw.trans hd)).2 c).trans hm⟩⟩

theorem smooth_value (g : LiftedFunction Tag N) (r : RepresentativeAt g L x) : SmoothAt (g.value r.representative) x :=
  (g.smooth r.representative).contDiffAt ((g.domain_open r.representative).mem_nhds r.contains)

/-- An evaluation of the function gives the bounds at its points. -/
theorem of_evaluation {D : Set ℂ} {input : ℂ → ComplexSpace N} (e : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D)
    (jets : ∀ w : List (ComplexDerivativeSlot N), w.length ≤ d → ‖e.jet w z‖ ≤ size)
    (defects : ∀ w : List (ComplexDerivativeSlot N), w.length ≤ d → ∀ c, ‖liftedDefect e w (.independent c) z‖ ≤ mass) :
    LiftedBound g e.lift (input z) d size mass := by
  obtain ⟨W, r, _, zW, tag, read⟩ := e.locally_represented z hz
  obtain ⟨dom, jet⟩ := read z ⟨zW, hz⟩
  refine ⟨⟨r, dom, tag⟩, fun w hw => ⟨by rw [← jet w]; exact jets w hw, fun c => ?_⟩⟩
  rw [jet_wirtBar (smooth_value g ⟨r, dom, tag⟩) w c, ← jet, ← jet]
  change ‖Complex.I / 2 * liftedDefect e w (.independent c) z‖ ≤ _
  have half : ‖Complex.I / 2‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I]
    norm_num
  rw [norm_mul, half]
  linarith [norm_nonneg (liftedDefect e w (.independent c) z), defects w hw c]

/-- The bounds in the reading with all representatives. -/
theorem reading {m k n : ℕ} {F : FlagSignature m k} {b : Space n} {σ : Type} {At : σ → PacketAtlas Tag F n b} {sign : Bool}
    {p : Fin (m + 1)} {s : σ} {α : Space p.val} {x : ComplexSpace (n + k)}
    (h : LiftedBound ((At s).raw sign ⟨p, α⟩) L x d size mass) :
    SmoothAt (Reading.value s α (.full (At := At) (sign := sign) L)) x ∧
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d →
        ‖complexIndependentJet w (Reading.value s α (.full (At := At) (sign := sign) L)) x‖ ≤ size ∧
          ∀ c, ‖complexIndependentJet w (wirtBar c (Reading.value s α (.full (At := At) (sign := sign) L))) x‖ ≤ mass := by
  obtain ⟨r, bound⟩ := h
  have near := Reading.value_full (At := At) (sign := sign) (s := s) (α := α) r
  refine ⟨Reading.value_smooth (Reading.mem_full (At := At) r), fun w hw => ⟨?_, fun c => ?_⟩⟩
  · rw [(jet_germ w near).eq_of_nhds]
    exact (bound w hw).1
  · rw [(jet_germ w (wirtBar_congr near c)).eq_of_nhds]
    exact (bound w hw).2 c

end LiftedBound

/-! ### Sources -/

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- A point of a room which lies in no collar of an earlier room. -/
def OffCollars {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  ∀ p, p < j → z ∉ (G.room sign p).collar

/-- Off the earlier collars a source is below the sum of the exponentials of the admitted costs.
Source: `03-separation.tex:174–205`; `04-calculus.tex:110–127`. -/
theorem source_le {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) {p K : ℝ} (p0 : 0 < p) (precision : p ≤ s.precision) (lower : p ≤ s.costLower)
    (prefactor : s.prefactor ≤ K) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) (ready : H.Ready T.path z.re)
    (clear : OffCollars T.geometry sign j z) :
    ‖s.value z‖ ≤ K * defectSize (T.geometry.determination sign j) j (p * p) z := by
  have K0 : 0 < K := s.prefactor_positive.trans_le prefactor
  by_cases zero : s.value z = 0
  · rw [zero, norm_zero]
    exact mul_nonneg K0.le (defectSize_nonneg _ _ _ _)
  have support := s.support (Function.mem_support.mpr zero)
  have cost := s.cost_comparison z hz ready zero
  have positive := s.cost_positive z hz ready zero
  have bound := s.estimate z hz ready
  generalize hM : s.mechanism = M at support cost
  cases M with
  | join i earlier => exact (clear i earlier support).elim
  | cutoff c r earlier dependent children node later =>
    rw [cutoff_baseline] at cost
    have base := cutoffCost_nonneg T.geometry hz r later
    have less : p * p * cutoffCost (T.geometry.determination sign j) r node z ≤ s.precision * s.cost z := by
      calc p * p * cutoffCost (T.geometry.determination sign j) r node z
          = p * (p * cutoffCost (T.geometry.determination sign j) r node z) := mul_assoc _ _ _
        _ ≤ p * (s.costLower * cutoffCost (T.geometry.determination sign j) r node z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lower base) p0.le
        _ ≤ p * s.cost z := mul_le_mul_of_nonneg_left cost p0.le
        _ ≤ s.precision * s.cost z := mul_le_mul_of_nonneg_right precision positive.le
    calc ‖s.value z‖ ≤ s.prefactor * Real.exp (-s.precision * s.cost z) := bound
      _ ≤ K * Real.exp (-(p * p) * cutoffCost (T.geometry.determination sign j) r node z) :=
          mul_le_mul prefactor (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le K0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_defectSize _ ⟨earlier, dependent, children, later⟩ _ _) K0.le

theorem sum_sources_le {count bound : ℕ} {f : Fin count → ℂ} {M : ℝ} (M0 : 0 ≤ M) (le : count ≤ bound) (each : ∀ q, ‖f q‖ ≤ M) :
    ‖∑ q, f q‖ ≤ bound * M := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ => each q).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) M0

theorem norm_le_of_logPlus {v : ℂ} {M : ℝ} (h : logPlusNorm v ≤ M) : ‖v‖ ≤ Real.exp M := by
  have pos : (0 : ℝ) < max 1 ‖v‖ := zero_lt_one.trans_le (le_max_left _ _)
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp pos).mp h)

theorem requested_of_demand {T : PacketTest F n b R} {S : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (h : T.MainDemandAt S sign α z) : S.RequestedMainLabel sign α := by
  rcases h with ⟨_, _, _, mem, _⟩ | ⟨v, hv, node, side, label, owned, _⟩
  · exact Or.inl mem
  · exact Or.inr ⟨v, hv, node, side, label, owned⟩

/-! ### Payers -/

variable {ι : Type} {A : ControlledPacketTests F b R ι}

/-- The size of the derivatives of a raw function at a point: the own scale and the exceptional constant.
Source: `03-separation.tex:149–172`. -/
def growthSize {P : FreePath F} (D : BandDetermination P) (j : Fin m) (K : ℝ) (z : ℂ) : ℝ :=
  K * (D.scale j z).re + K * P.enteringExceptional j

end Hilbert16.CleanRoom.Series
