import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSideClear
import Hilbert16.CleanRoom.Calculus.PositiveSideCosine
import Hilbert16.CleanRoom.Calculus.PositiveTwoPoint
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # The clauses of the side point read on the given response

Along members of the response of a configuration at points ready at the levels `q`, past the common start, eventually
the flag error is at most `1 / 10`, every angle over its rate is at most `1 / 2`, and the rate times the cosine of the
band phase at the side is at most any given `δ > 0`: the angles are the common angles of the angular rooms, the rates
are at least `q`, and the error has a common vanishing modulus. A second geometry whose angle at a band is at least
`51 / 20` times the common angle and at least `2 δ`, with the same rate, the same band logarithm at the side point and
at the point, the side point in its room and a small error, then meets all clauses of the side point.
Source: `02-flags.tex:581–634,672–690`; `03-separation.tex:44–50,106–112`; `04-calculus.tex:50–54`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b}

/-- Along members of the response at points ready at the levels `q`, eventually, past the common start, the error is at
most `1 / 10` and at every band the angle over the rate is at most `1 / 2` and the rate times the side cosine is at
most `δ`. Source: `02-flags.tex:581–597,672–690`; `04-calculus.tex:50–54`. -/
theorem CoreConfiguration.eventually_side_parts (c : CoreConfiguration D continuation room words) {δ : ℝ}
    (hδ : 0 < δ) (i : ℕ → c.ι) (u : ℕ → ℝ)
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (u q)) :
    ∀ᶠ q in atTop, (c.O.family.test (i q)).geometry.commonStart < u q →
      (c.O.family.test (i q)).geometry.error.value (u q) ≤ 1 / 10 ∧
      ∀ sign (j : Fin m),
        (c.O.family.test (i q)).path.rate j (u q) * Real.cos (lateralSign sign *
          (((c.O.family.test (i q)).geometry.determination sign j).logarithm j
            (atHeight sign (u q) (((c.O.family.test (i q)).geometry.room sign j).side (u q)))).im) ≤ δ ∧
        (c.O.family.test (i q)).geometry.epsilon j / (c.O.family.test (i q)).path.rate j (u q) ≤ 1 / 2 := by
  obtain ⟨p, _, hp⟩ := c.angular
  have hcos := c.eventually_side_rate_cos hδ i u ready
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ v, U ≤ v → c.O.family.geometry_error.value v ≤ 1 / 10 := by
    have h := c.O.family.geometry_error.tends_zero.eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
    exact Filter.eventually_atTop.mp h
  have heps : ∀ᶠ q : ℕ in atTop, ∀ j : Fin m, 2 * p.epsilon j ≤ (q : ℝ) := by
    refine Filter.eventually_all.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop ⌈2 * p.epsilon j⌉₊] with q hq
    exact (Nat.le_ceil _).trans (by exact_mod_cast hq)
  filter_upwards [hcos, eventually_ge_atTop (⌈Real.exp U⌉₊ + 1), heps] with q hq hqU hqe hpast
  set T := c.O.family.test (i q) with hT
  have rdy : (rateGapLevelThreshold m q).Ready T.path (u q) := (c.O.ready_iff (i q) _ (u q)).mpr (ready q)
  have pstart : T.path.start < u q := T.geometry.path_start.trans_lt hpast
  have hlog := rateGapLevelThreshold_log_ge rdy T.path.smallestNode
  rw [T.path.smallest_log _ pstart] at hlog
  have hqU' : Real.exp U < (q : ℝ) := by
    have h1 : Real.exp U ≤ (⌈Real.exp U⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp U⌉₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqU
    push_cast at h2
    linarith
  have hReU : U ≤ u q := (Real.exp_lt_exp.mp (hqU'.trans_le hlog)).le
  have hqpos : (0 : ℝ) < q := lt_of_le_of_lt (Real.exp_pos U).le hqU'
  refine ⟨(c.O.family.geometry_error_bound (i q) (u q) (T.cut_lt_of_commonStart_lt hpast).le).trans (hU _ hReU),
    fun sign j => ⟨hq sign j (by rw [T.geometry.common_start]; exact hpast), ?_⟩⟩
  have hrate : (q : ℝ) ≤ T.path.rate j (u q) := rateGapLevelThreshold_speed_ge rdy j
  have hepsj : T.geometry.epsilon j = p.epsilon j := by
    rw [hT, c.keeps.1 (i q) j]
    exact (hp (i q)).1 j
  rw [div_le_iff₀ (hqpos.trans_le hrate), hepsj]
  linarith [hqe j]

#print axioms CoreConfiguration.eventually_side_parts

/-- The clauses of the side point at a band from their parts: those of the given geometry (its error, its angle over
its rate, its side cosine below half a lower bound of the angle of the second geometry) and those of the second
geometry (the side point in its room, the same rate and band logarithms, its error, and its angle at least `51 / 20`
times the given one). Source: `03-separation.tex:44–50,106–112`. -/
theorem sidePointClauses_of_parts {P P' : FreePath F} (O : AngularGeometry P) (G : AngularGeometry P') (sign : Bool)
    (i : Fin m) (z : ℂ) {ε₀ : ℝ}
    (wRoom : atHeight sign z.re ((O.room sign i).side z.re) ∈ (G.room sign i).domain)
    (sameW : (O.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re)) =
      (G.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re)))
    (hrate : P'.rate i z.re = P.rate i z.re)
    (sideCos : P.rate i z.re * Real.cos (lateralSign sign *
      ((O.determination sign i).logarithm i (atHeight sign z.re ((O.room sign i).side z.re))).im) ≤ ε₀ / 2)
    (sameZ : z ∈ (O.room sign i).domain → z ∈ (G.room sign i).domain →
      (O.determination sign i).logarithm i z = (G.determination sign i).logarithm i z)
    (large : ε₀ ≤ G.epsilon i) (ratio : 51 / 20 * O.epsilon i ≤ G.epsilon i) (hpos : 0 < P.rate i z.re)
    (errO : O.error.value z.re ≤ 1 / 10) (errG : G.error.value z.re ≤ 1 / 10)
    (cosO : O.epsilon i / P.rate i z.re ≤ 1 / 2) :
    SidePointClauses O G sign i z := by
  refine ⟨wRoom, sameW, hrate, sideCos.trans (by linarith), sameZ, ?_, errO, errG, cosO⟩
  rw [hrate, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ratio hpos.le

#print axioms sidePointClauses_of_parts

end Hilbert16.CleanRoom
