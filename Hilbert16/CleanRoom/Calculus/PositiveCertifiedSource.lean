import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedInputs
/-! # The source of the inside points from certified families and terminal families along them

The source of the inside points for the derivative packets asks, along every sequence of inside points, one terminal
family of the derivative packet at the zero leaf with the clauses of the source at the points. Two named premises give
it at the points of positive height: certified families of the derivative datum through the points of the members of
the input family (the interface read from `CertifiedThroughTheta`, without the evaluations of the members), and terminal
families at the zero leaf along certified families which keep their tests at the points (`KeepsCertified`), with small
narrowing errors and the raw domain of the band. The inputs, rates and lifts pass from the certified tests to the
next tests along the paths, and to the response through its seeds; the band logarithms agree where lifts and inputs
do; the member's side cosine and error are small far out; and the kept points give the narrowing's room, the angle and
the point clear of the previous collar. The inside points lie on or above the real ray; the points of the first band
below it are read through the other side (`usable_other_side`).
Source: `03-separation.tex:78–112,244–251,1065–1147,1211–1299,1335–1354`; `04-calculus.tex:494–534,695–817`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours
  Hilbert16.InversePackets.DatumEstimates
  Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- Band logarithms of two flag evaluations agree where their lifts, inputs and logarithm functions do. -/
theorem logarithm_eq_of_flags {C' : PacketCore Tag F n b} (hlog : C'.logarithm = C.logarithm)
    {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (E : PacketFlagEvaluation C T) (E' : PacketFlagEvaluation C' T') (sign : Bool) (j : Fin m)
    (lift : E.lift sign j = E'.lift sign j) {z : ℂ} (input : T.input z = T'.input z)
    (hz : z ∈ (T.geometry.room sign j).domain) (hz' : z ∈ (T'.geometry.room sign j).domain) (l : Fin m) :
    (T.geometry.determination sign j).logarithm l z = (T'.geometry.determination sign j).logarithm l z := by
  rw [← E.logarithm_identity sign j l z hz, ← E'.logarithm_identity sign j l z hz',
    evaluation_jet_eq_germJet _ hz, evaluation_jet_eq_germJet _ hz', E.logarithm_lift, E'.logarithm_lift, lift, input,
    hlog]

/-- Along members of the input family at points ready at the levels `q`, eventually, past the common start, the error
is at most `1 / 10`. -/
theorem CoreConfiguration.eventually_seed_error (c : CoreConfiguration D continuation room words) (i : ℕ → c.ι)
    (u : ℕ → ℝ) (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (u q)) :
    ∀ᶠ q in atTop, (c.A.test (i q)).geometry.commonStart < u q →
      (c.A.test (i q)).geometry.error.value (u q) ≤ 1 / 10 := by
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ v, U ≤ v → c.A.geometry_error.value v ≤ 1 / 10 := by
    have h := c.A.geometry_error.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
    exact Filter.eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (⌈Real.exp U⌉₊ + 1)] with q hqU hpast
  set T := c.A.test (i q) with hT
  have pstart : T.path.start < u q := T.geometry.path_start.trans_lt hpast
  have hlog := rateGapLevelThreshold_log_ge (ready q) T.path.smallestNode
  rw [T.path.smallest_log _ pstart] at hlog
  have hqU' : Real.exp U < (q : ℝ) := by
    have h1 : Real.exp U ≤ (⌈Real.exp U⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp U⌉₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqU
    push_cast at h2
    linarith
  have hReU : U ≤ u q := (Real.exp_lt_exp.mp (hqU'.trans_le hlog)).le
  exact (c.A.geometry_error_bound (i q) (u q) (T.cut_lt_of_commonStart_lt hpast).le).trans (hU _ hReU)

/-- The last band. -/
abbrev lastBand (h : 0 < m) : Fin m := ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩

end Hilbert16.CleanRoom
