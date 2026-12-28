import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedInputs
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedSource
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivChainAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveInsideSequences
import Hilbert16.CleanRoom.Calculus.PositiveInsideSource
import Hilbert16.CleanRoom.Calculus.PositiveJointCases
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveJointSmall
import Hilbert16.CleanRoom.Calculus.PositiveReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveReadFreeAssembly
import Hilbert16.CleanRoom.Calculus.PositiveReadValues
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveSubseqJoint
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.SuccessorFamilies
/-! # The joint source of the bounds from the joint premises

Along a sequence of inside points of band `j`, the joint transport gives one subsequence and certified families of the
data of all words up to the bound of the request on the same tests; the tests of the read word carry the points. The
terminal families along them at the leaves of band `j` (a special leaf and prefixed leaves, finitely many) are
asked at half the members' angle at band `j`; their smallest angle at band `j - 1` fixes the angle asked of the leaves
of band `j - 1`, a quarter of it and half the members'. Their angles fix the bound of the side cosines, and one tail
passes all tails of the leaves and the small errors and side cosines. Along a further subsequence the points lie above
the good contour plus collar of band `j - 1` of every next test of the first set (case A, band `j` read) or at every
member at or below it for one leaf (case B, the fringe and band `j - 1` read). At the first band only case A arises
(`CoreConfiguration.jointSource_general`). With the zero leaf of the word this is the joint source of the bounds
(`CoreConfiguration.jointBoundSource_of_premises`), with the leaf of exponent `1` at the node of the earliest free
index and the prefixed leaves of the node the joint source after a free derivative
(`CoreConfiguration.jointFreeSource_of_premises`). Source: `03-separation.tex:78–112,1128–1147,1211–1299,1335–1427`;
`04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
  {words : PacketRequest m n k b} {hm : 0 < m} {Lf Lc : ℝ}

/-- A point of the usable band of a member of a response lies at most at the side of that band of the member of the
tests: the room of the response lies in the member's, past both starts, with the same side.
Source: `03-separation.tex:115–117`; `04-calculus.tex:93–122`. -/
theorem FlagPacketResponse.height_le_member_side {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (O : FlagPacketResponse A seed)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ usablePacketBand (O.family.test i) sign j) :
    signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re := by
  have hA := O.domain_subset i sign j hz.1
  rw [← (O.contours i sign j z.re hz.1.1 hA.1).2]
  exact hz.2

/-- The placed leaves along a sequence of inside points of band `j`, for a special leaf `x₀` and prefixed leaves with the
exponent at a band `rr b` of the read band `b`, from the joint transport and the terminal families along certified
families: along a subsequence, all at band `j` with the first exponent, or all at the band before with the second, at
points in the member's fringe of that band. -/
theorem CoreConfiguration.jointSource_generalUsing {mode : TerminalStripMode} (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    {box : Set (ComplexSpace n)} (cert : JointCertifiedAlongUsing mode c Dc (wordBound c.request') box Lf Lc)
    {S : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)} (hSlen : ∀ x ∈ S, x.1.length ≤ wordBound c.request')
    (hterm : ∀ x ∈ S, ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAtUsing mode (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc)
    (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q))
    (x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (rr : Fin m → Fin m) (A A' : ℝ)
    (hS₁ : bandLeaves Dc (wordBound c.request') x₀ sign j (rr j) A ⊆ S)
    (hS₂ : ∀ bnd : Fin m, bnd.val + 1 = j.val → bandLeaves Dc (wordBound c.request') x₀ sign bnd (rr bnd) A' ⊆ S) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((LeafPlacedAtUsing mode c Dc x₀ sign j (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A sign j (rr j) (fun q => i (ψ q)) (fun q => z (ψ q))) ∨
      ∃ bnd : Fin m, bnd.val + 1 = j.val ∧
        (∀ q, z (ψ q) ∈ ((c.O.family.test (i (ψ q))).geometry.room sign bnd).fringe) ∧
        LeafPlacedAtUsing mode c Dc x₀ sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A' sign bnd (rr bnd) (fun q => i (ψ q))
          (fun q => z (ψ q))) := by
  classical
  set L := wordBound c.request' with hL
  have hx₀ : x₀.1.length ≤ L := hSlen x₀ (hS₁ (Or.inl rfl))
  obtain ⟨Rw, K, W, Np, joinless, along⟩ := cert
  obtain ⟨ψ₁, R', S₀, hψ₁, fam⟩ := along sign j i z (fun q => c.O.domain_subset _ sign j (inside q).1.1)
    (fun q => (inside q).2.2.2) (fun q => FlagPacketResponse.height_le_member_side c.O (inside q).1) lead
    (fun H rg => eventually_ready_of_levels (P := fun q => (c.A.test (i q)).path) (u := fun q => (z q).re) ready H rg)
  choose Sf hSf using fam
  obtain ⟨-, stripW, -, tendW, boundsW, certW, sameW⟩ := hSf x₀.1 hx₀
  -- the leaves along the tests of the read word
  have leafFam : ∀ (low : Fin m → ℝ), (∀ l, 0 < low l) →
      ∀ (x : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (hx : x ∈ S),
      ∃ (N : ℕ) (T : ControlledTerminalFamily (Dc.data x.1).pathSupply (lastBand hm) x.2.1 x.2.2
          (Nat.sub_add_cancel hm)),
        (∀ l : Fin m, (l = j ∨ l.val + 1 = j.val) → 2 * T.epsilon l ≤ low l) ∧ T.backstep ≤ Lc ∧
        ∀ q, T.anchor q = (z (ψ₁ (q + N))).re ∧
          LeafAt (T.isolated q) ((Sf x₀.1 hx₀).family.test (q + N)) (c.seed (i (ψ₁ (q + N)))).lift sign j
            (z (ψ₁ (q + N))) := by
    intro low hlow x hx
    obtain ⟨cS, -, anch, tend, -, clauses, same⟩ := hSf x.1 (hSlen x hx)
    obtain ⟨N, T, angles, back, per⟩ := hterm x hx (Rw x.1) (joinless x.1 (hSlen x hx)).1 (joinless x.1 (hSlen x hx)).2
      (Sf x.1 (hSlen x hx)) cS anch sign j
      (fun q => z (ψ₁ q)) low hlow tend (fun q => (clauses q).2.2.2.2.1)
    exact ⟨N, T, angles, back, fun q => ⟨(per q).1,
      (per q).2.transfer ((same (q + N)).trans (sameW (q + N)).symm) (clauses (q + N)).2.1⟩⟩
  -- the angles of the members
  obtain ⟨par, _, hpar⟩ := c.angular
  have hεA : ∀ (i' : c.ι) (l : Fin m), (c.A.test i').geometry.epsilon l = (c.A.test (i 0)).geometry.epsilon l :=
    fun i' l => ((hpar i').1 l).trans ((hpar (i 0)).1 l).symm
  have hεpos : ∀ l, 0 < (c.A.test (i 0)).geometry.epsilon l := fun l => (c.A.test (i 0)).geometry.epsilon_positive l
  -- the first set
  choose N₁ T₁ angle₁ back₁ per₁ using leafFam (fun l => (c.A.test (i 0)).geometry.epsilon l) hεpos
  have fin₁ := finite_bandLeaves Dc L x₀ sign j (rr j) A
  obtain ⟨M₁, hM₁⟩ := exists_ge_on fin₁ (fun x => if hx : x ∈ S then N₁ x hx else 0)
  have tail₁ : ∀ x ∈ bandLeaves Dc L x₀ sign j (rr j) A, ∀ hx, N₁ x hx ≤ M₁ := fun x hxs hx => by
    have h := hM₁ x hxs
    try dsimp only at h
    rwa [dif_pos hx] at h
  have hC₁ : (Dc.packet x₀.1).logarithm = C.logarithm := Dc.logarithm x₀.1
  by_cases hj0 : j.val = 0
  · -- the first band: only case A
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (c.eventually_joint_small i z hψ₁ inside ready
      (fun q => (Sf x₀.1 hx₀).family.test q) (fun q => (Sf x₀.1 hx₀).evaluation q) certW boundsW one_pos)
    obtain ⟨zero, leaves⟩ := c.placedA_of_jointUsing (mode := mode) Dc i z inside hC₁ (fun q => (Sf x₀.1 hx₀).family.test q)
      (fun q => (Sf x₀.1 hx₀).evaluation q) certW (TerminalStripMode.tests_of_certified stripW) tendW hS₁ N₁ T₁ per₁ back₁
      (fun x hx => angle₁ x hx j (Or.inl rfl))
      (fun i' => hεA i' j) (M := max M₀ M₁) (fun x hxs hx => (tail₁ x hxs hx).trans (le_max_right _ _))
      strictMono_id (fun q hq => ⟨(hM₀ q ((le_max_left _ _).trans hq)).1, (hM₀ q ((le_max_left _ _).trans hq)).2.1⟩)
      (fun q hj0' => absurd hj0 (by omega))
    exact ⟨fun q => ψ₁ (q + max M₀ M₁), fun a a' h => hψ₁ (Nat.add_lt_add_right h _), Or.inl ⟨zero, leaves⟩⟩
  -- a later band: the band before
  set bnd : Fin m := ⟨j.val - 1, by omega⟩ with hbnd
  have hj : bnd.val + 1 = j.val := by simp only [hbnd]; omega
  -- the smallest first angle at the band before
  obtain ⟨εmin, hεmin, hεmin_le⟩ := exists_pos_le_on fin₁
    (fun x => if hx : x ∈ S then (T₁ x hx).epsilon bnd else 1) (fun x _ => by
      try dsimp only
      split_ifs with hx
      · exact (T₁ x hx).epsilon_positive bnd
      · exact one_pos)
  -- the second set
  have hlow₂ : ∀ l, 0 < min (εmin / 2) ((c.A.test (i 0)).geometry.epsilon l) := fun l =>
    lt_min (by linarith) (hεpos l)
  choose N₂ T₂ angle₂ back₂ per₂ using leafFam (fun l => min (εmin / 2) ((c.A.test (i 0)).geometry.epsilon l)) hlow₂
  have fin₂ := finite_bandLeaves Dc L x₀ sign bnd (rr bnd) A'
  obtain ⟨M₂, hM₂⟩ := exists_ge_on fin₂ (fun x => if hx : x ∈ S then N₂ x hx else 0)
  have tail₂ : ∀ x ∈ bandLeaves Dc L x₀ sign bnd (rr bnd) A', ∀ hx, N₂ x hx ≤ M₂ := fun x hxs hx => by
    have h := hM₂ x hxs
    try dsimp only at h
    rwa [dif_pos hx] at h
  -- the bound of the side cosines
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := exists_pos_le_on (fin₁.prod (Set.finite_univ (α := Fin m)))
    (fun x => if hx : x.1 ∈ S then (T₁ x.1 hx).epsilon x.2 / 2 else 1) (fun x _ => by
      try dsimp only
      split_ifs with hx
      · exact half_pos ((T₁ x.1 hx).epsilon_positive x.2)
      · exact one_pos)
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := exists_pos_le_on (fin₂.prod (Set.finite_univ (α := Fin m)))
    (fun x => if hx : x.1 ∈ S then (T₂ x.1 hx).epsilon x.2 / 2 else 1) (fun x _ => by
      try dsimp only
      split_ifs with hx
      · exact half_pos ((T₂ x.1 hx).epsilon_positive x.2)
      · exact one_pos)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have cos₁ : ∀ x ∈ bandLeaves Dc L x₀ sign j (rr j) A, ∀ hx (l : Fin m), min δ₁ δ₂ ≤ (T₁ x hx).epsilon l / 2 :=
    fun x hxs hx l => by
      have h := hδ₁le (x, l) (Set.mk_mem_prod hxs (Set.mem_univ l))
      try dsimp only at h
      rw [dif_pos hx] at h
      exact (min_le_left _ _).trans h
  have cos₂ : ∀ y ∈ bandLeaves Dc L x₀ sign bnd (rr bnd) A', ∀ hy (l : Fin m), min δ₁ δ₂ ≤ (T₂ y hy).epsilon l / 2 :=
    fun y hys hy l => by
      have h := hδ₂le (y, l) (Set.mk_mem_prod hys (Set.mem_univ l))
      try dsimp only at h
      rw [dif_pos hy] at h
      exact (min_le_right _ _).trans h
  -- one tail
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (c.eventually_joint_small i z hψ₁ inside ready
    (fun q => (Sf x₀.1 hx₀).family.test q) (fun q => (Sf x₀.1 hx₀).evaluation q) certW boundsW hδ)
  set M := max M₀ (max M₁ M₂) with hM
  have tail₁' : ∀ x ∈ bandLeaves Dc L x₀ sign j (rr j) A, ∀ hx, N₁ x hx ≤ M := fun x hxs hx =>
    (tail₁ x hxs hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have tail₂' : ∀ y ∈ bandLeaves Dc L x₀ sign bnd (rr bnd) A', ∀ hy, N₂ y hy ≤ M := fun y hys hy =>
    (tail₂ y hys hy).trans ((le_max_right _ _).trans (le_max_right _ _))
  have small : ∀ q, M ≤ q → _ := fun q hq => hM₀ q ((le_max_left _ _).trans hq)
  -- the two cases
  obtain ⟨ψ₃, hψ₃, split⟩ := exists_subseq_cases (fun q => ∀ x ∈ bandLeaves Dc L x₀ sign j (rr j) A,
    ∀ hx : x ∈ S,
    (((T₁ x hx).isolated (q + (M - N₁ x hx))).next.test.geometry.room sign bnd).good (z (ψ₁ (q + M))).re +
      (((T₁ x hx).isolated (q + (M - N₁ x hx))).next.test.geometry.room sign bnd).collarWidth (z (ψ₁ (q + M))).re <
      signedHeight sign (z (ψ₁ (q + M))))
  have hψ : StrictMono (fun q => ψ₁ (ψ₃ q + M)) := fun a a' h => hψ₁ (Nat.add_lt_add_right (hψ₃ h) _)
  rcases split with hA | hB
  · obtain ⟨zero, leaves⟩ := c.placedA_of_jointUsing (mode := mode) Dc i z inside hC₁ (fun q => (Sf x₀.1 hx₀).family.test q)
      (fun q => (Sf x₀.1 hx₀).evaluation q) certW (TerminalStripMode.tests_of_certified stripW) tendW hS₁ N₁ T₁ per₁ back₁
      (fun x hx => angle₁ x hx j (Or.inl rfl))
      (fun i' => hεA i' j) tail₁' hψ₃ (fun q hq => ⟨(small q hq).1, (small q hq).2.1⟩)
      (fun q _ x hxs hx => hA q x hxs hx)
    exact ⟨fun q => ψ₁ (ψ₃ q + M), hψ, Or.inl ⟨zero, leaves⟩⟩
  · have below : ∀ q, ∃ x ∈ bandLeaves Dc L x₀ sign j (rr j) A, ∃ hx : x ∈ S,
        signedHeight sign (z (ψ₁ (ψ₃ q + M))) ≤
          (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign bnd).good
            (z (ψ₁ (ψ₃ q + M))).re +
          (((T₁ x hx).isolated (ψ₃ q + (M - N₁ x hx))).next.test.geometry.room sign bnd).collarWidth
            (z (ψ₁ (ψ₃ q + M))).re := fun q => by
      by_contra hcon
      push Not at hcon
      exact hB q hcon
    obtain ⟨fringe, zero, leaves⟩ := c.placedB_of_jointUsing (mode := mode) Dc hj i z inside hC₁ (fun q => (Sf x₀.1 hx₀).family.test q)
      (fun q => (Sf x₀.1 hx₀).evaluation q) certW (TerminalStripMode.tests_of_certified stripW) tendW (hS₂ bnd hj) N₁ T₁ per₁ N₂ T₂
      per₂ back₂
      (fun x hxs hx y _ hy => by
        have h1 := angle₂ y hy bnd (Or.inr hj)
        have h2 := hεmin_le x hxs
        try dsimp only at h2
        rw [dif_pos hx] at h2
        have h3 := min_le_left (εmin / 2) ((c.A.test (i 0)).geometry.epsilon bnd)
        linarith)
      (fun y hy => (angle₂ y hy bnd (Or.inr hj)).trans (min_le_right _ _)) (fun i' => hεA i' bnd)
      cos₁ cos₂ tail₁' tail₂' hψ₃ (fun q hq => ⟨(small q hq).1, (small q hq).2.2.1, (small q hq).2.2.2⟩) below
    exact ⟨fun q => ψ₁ (ψ₃ q + M), hψ, Or.inr ⟨bnd, hj, fringe, zero, leaves⟩⟩

theorem CoreConfiguration.jointSource_general (c : CoreConfiguration D continuation room words)
    (Dc : DerivativeChain C hm) {far : RateThreshold m}
    {box : Set (ComplexSpace n)} (cert : JointCertifiedAlong c Dc (wordBound c.request') box Lf Lc)
    {S : Set (List (ComplexDerivativeSlot (n + k)) × Space m × ℝ)} (hSlen : ∀ x ∈ S, x.1.length ≤ wordBound c.request')
    (hterm : ∀ x ∈ S, ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ → R₀.ordinary.larger ⊆ box →
      TerminalAlongCertifiedAt (Dc.data x.1) R₀ (lastBand hm) (Nat.sub_add_cancel hm) x.2.1 x.2.2 Lc)
    (sign : Bool) (j : Fin m) (i : ℕ → c.ι) (z : ℕ → ℂ)
    (inside : ∀ q, InsidePoint c.O far (i q, sign, j) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (c.A.test (i q)).path (z q).re)
    (lead : ∀ q : ℕ, Lf ≤ familyLead c.A (i q) (z q))
    (x₀ : List (ComplexDerivativeSlot (n + k)) × Space m × ℝ) (rr : Fin m → Fin m) (A A' : ℝ)
    (hS₁ : bandLeaves Dc (wordBound c.request') x₀ sign j (rr j) A ⊆ S)
    (hS₂ : ∀ bnd : Fin m, bnd.val + 1 = j.val → bandLeaves Dc (wordBound c.request') x₀ sign bnd (rr bnd) A' ⊆ S) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((LeafPlacedAt c Dc x₀ sign j (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A sign j (rr j) (fun q => i (ψ q)) (fun q => z (ψ q))) ∨
      ∃ bnd : Fin m, bnd.val + 1 = j.val ∧
        (∀ q, z (ψ q) ∈ ((c.O.family.test (i (ψ q))).geometry.room sign bnd).fringe) ∧
        LeafPlacedAt c Dc x₀ sign bnd (fun q => i (ψ q)) (fun q => z (ψ q)) ∧
        PrefixLeavesPlaced c Dc (wordBound c.request') A' sign bnd (rr bnd) (fun q => i (ψ q))
          (fun q => z (ψ q))) :=
  c.jointSource_generalUsing (mode := .slow) Dc cert hSlen hterm sign j i z inside ready lead x₀ rr A A' hS₁ hS₂

#print axioms FlagPacketResponse.height_le_member_side
#print axioms CoreConfiguration.jointSource_generalUsing
#print axioms CoreConfiguration.jointSource_general

end Hilbert16.CleanRoom
