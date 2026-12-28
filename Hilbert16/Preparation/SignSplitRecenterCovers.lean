import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DefinableRestriction
import Hilbert16.Preparation.PreparedFamilyRestriction
import Hilbert16.Preparation.PreparedPairComparability
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.StructuralRecenterPieces
/-!
# Sign-split recenter covers

The center separation keeps a constant sign on three definable base
loci, lifted to cylinders covering the source. On the zero locus the
second family recenters with full exponents; on the signed thin loci,
where the first distance vanishes, it recenters with zero exponents;
on the remainder both distances are nonzero. The remainder carries no
recenter claim: it is the open middle band.
-/

namespace Hilbert16.Preparation

open Set

/-- Sign-split recenter cover: agreeing centers recenter fully, signed
thin loci recenter with zero exponents, remainder has both distances
nonzero. -/
theorem exists_sign_split_recenter_cover {n N M : ℕ}
    {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ}
    {g : Fin M → Space (n + 1) → ℝ}
    (P : PreparedFamily C f) (Q : PreparedFamily C g)
    (hC : GloballySubanalytic C) :
    ∃ E : Fin 4 → Set (Space (n + 1)),
      let S0 : Set (Space (n + 1)) := {z | z ∈ C ∧
        Q.center (Fin.init z) - P.center (Fin.init z) = 0}
      let d1 : Space (n + 1) → ℝ :=
        fun z => z (Fin.last n) - P.center (Fin.init z)
      (∀ i, GloballySubanalytic (E i)) ∧ (∀ i, E i ⊆ C) ∧
      (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
      (∀ z ∈ C, ∃ i, z ∈ E i) ∧
      Nonempty {R : PreparedFamily (E 0) g // R.center = P.center} ∧
      Nonempty {R : PreparedFamily (E 1) g //
        R.center = P.center ∧ ∀ i, R.exponent i = 0} ∧
      Nonempty {R : PreparedFamily (E 2) g //
        R.center = P.center ∧ ∀ i, R.exponent i = 0} ∧
      ((∀ z ∈ E 3, d1 z ≠ 0) ∧
        ∀ z ∈ E 3, Q.center (Fin.init z) - P.center (Fin.init z) ≠ 0) := by
  classical
  have hbase : GloballySubanalytic (parameterBase C) :=
    GloballySubanalytic.projection hC
  have hmaps : MapsTo Fin.init C (parameterBase C) := by
    rintro z hz
    exact ⟨z (Fin.last n), by simpa only [Fin.snoc_init_self] using hz⟩
  have hinit (j : Fin n) :
      GloballySubanalyticOn C (fun z => (Fin.init z) j) := by
    have h := GloballySubanalyticOn.coordinate hC j.castSucc
    refine h.congr (fun z _ => ?_)
    simp only [Fin.init_def]
  have hQC : GloballySubanalyticOn C (fun z => Q.center (Fin.init z)) :=
    Q.centerDefinable.comp hC Fin.init (fun j => hinit j) hmaps
  have hPC : GloballySubanalyticOn C (fun z => P.center (Fin.init z)) :=
    P.centerDefinable.comp hC Fin.init (fun j => hinit j) hmaps
  have hdeltaC : GloballySubanalyticOn C
      (fun z => Q.center (Fin.init z) - P.center (Fin.init z)) := by
    have hneg : GloballySubanalyticOn C (fun z => -P.center (Fin.init z)) :=
      ((GloballySubanalyticOn.const hC (-1)).mul hPC hC).congr
        (fun z _ => by simp only [neg_one_mul])
    exact (hQC.add hneg hC).congr (fun z _ => by rw [sub_eq_add_neg])
  have hlast : GloballySubanalyticOn C (fun z => z (Fin.last n)) :=
    GloballySubanalyticOn.coordinate hC (Fin.last n)
  have hd1 : GloballySubanalyticOn C
      (fun z => z (Fin.last n) - P.center (Fin.init z)) := by
    have hneg : GloballySubanalyticOn C (fun z => -P.center (Fin.init z)) :=
      ((GloballySubanalyticOn.const hC (-1)).mul hPC hC).congr
        (fun z _ => by simp only [neg_one_mul])
    exact (hlast.add hneg hC).congr (fun z _ => by rw [sub_eq_add_neg])
  have hdeltaB : GloballySubanalyticOn (parameterBase C)
      (fun p => Q.center p - P.center p) := by
    have hneg : GloballySubanalyticOn (parameterBase C)
        (fun p => -P.center p) :=
      ((GloballySubanalyticOn.const hbase (-1)).mul
        P.centerDefinable hbase).congr
        (fun p _ => by simp only [neg_one_mul])
    exact (Q.centerDefinable.add hneg hbase).congr
      (fun p _ => by rw [sub_eq_add_neg])
  have hZ0 : GloballySubanalytic
      {p : Space n | p ∈ parameterBase C ∧
        Q.center p - P.center p = 0} :=
    hdeltaB.eq_const 0
  have hnegB : GloballySubanalyticOn (parameterBase C)
      (fun p => -(Q.center p - P.center p)) :=
    ((GloballySubanalyticOn.const hbase (-1)).mul hdeltaB hbase).congr
      (fun p _ => by simp only [neg_one_mul])
  have hge : GloballySubanalytic
      {p : Space n | p ∈ parameterBase C ∧ 0 ≤ Q.center p - P.center p} := by
    have hsub := hnegB.sublevel_nonpos
    convert hsub using 1
    ext p
    simp only [Set.mem_ofPred_eq, neg_nonpos]
  have hle : GloballySubanalytic
      {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p ≤ 0} :=
    hdeltaB.sublevel_nonpos
  have hPos : GloballySubanalytic
      {p : Space n | p ∈ parameterBase C ∧ 0 < Q.center p - P.center p} := by
    have h := hge.inter hZ0.compl
    convert h using 1
    ext p
    show (p ∈ parameterBase C ∧ 0 < Q.center p - P.center p) ↔
      ((p ∈ parameterBase C ∧ 0 ≤ Q.center p - P.center p) ∧
        ¬(p ∈ parameterBase C ∧ Q.center p - P.center p = 0))
    constructor
    · rintro ⟨hbm, hlt⟩
      exact ⟨⟨hbm, hlt.le⟩, fun hcon => absurd hcon.2 (ne_of_gt hlt)⟩
    · rintro ⟨⟨hbm, hle'⟩, hne⟩
      exact ⟨hbm, lt_of_le_of_ne hle'
        (fun hcon => hne ⟨hbm, hcon.symm⟩)⟩
  have hNeg : GloballySubanalytic
      {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p < 0} := by
    have h := hle.inter hZ0.compl
    convert h using 1
    ext p
    show (p ∈ parameterBase C ∧ Q.center p - P.center p < 0) ↔
      ((p ∈ parameterBase C ∧ Q.center p - P.center p ≤ 0) ∧
        ¬(p ∈ parameterBase C ∧ Q.center p - P.center p = 0))
    constructor
    · rintro ⟨hbm, hlt⟩
      exact ⟨⟨hbm, hlt.le⟩, fun hcon => absurd hcon.2 (ne_of_lt hlt)⟩
    · rintro ⟨⟨hbm, hle'⟩, hne⟩
      exact ⟨hbm, lt_of_le_of_ne' hle'
        (fun hcon => hne ⟨hbm, hcon.symm⟩)⟩
  have hS0 : GloballySubanalytic {z : Space (n + 1) | z ∈ C ∧
      Q.center (Fin.init z) - P.center (Fin.init z) = 0} :=
    hdeltaC.eq_const 0
  have hSplus : GloballySubanalytic {z : Space (n + 1) | z ∈ C ∧
      Fin.init z ∈ {p : Space n | p ∈ parameterBase C ∧
        0 < Q.center p - P.center p}} :=
    hC.inter (hPos.coordinatePreimage Fin.castSucc)
  have hSminus : GloballySubanalytic {z : Space (n + 1) | z ∈ C ∧
      Fin.init z ∈ {p : Space n | p ∈ parameterBase C ∧
        Q.center p - P.center p < 0}} :=
    hC.inter (hNeg.coordinatePreimage Fin.castSucc)
  have hSplusC : {z : Space (n + 1) | z ∈ C ∧
      Fin.init z ∈ {p : Space n | p ∈ parameterBase C ∧
        0 < Q.center p - P.center p}} ⊆ C :=
    fun _ hz => hz.1
  have hSminusC : {z : Space (n + 1) | z ∈ C ∧
      Fin.init z ∈ {p : Space n | p ∈ parameterBase C ∧
        Q.center p - P.center p < 0}} ⊆ C :=
    fun _ hz => hz.1
  have hTplus : GloballySubanalytic {z : Space (n + 1) | z ∈
      {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
        {p : Space n | p ∈ parameterBase C ∧ 0 < Q.center p - P.center p}} ∧
      z (Fin.last n) - P.center (Fin.init z) = 0} :=
    (hd1.mono hSplus hSplusC).eq_const 0
  have hTminus : GloballySubanalytic {z : Space (n + 1) | z ∈
      {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
        {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p < 0}} ∧
      z (Fin.last n) - P.center (Fin.init z) = 0} :=
    (hd1.mono hSminus hSminusC).eq_const 0
  refine ⟨![{z : Space (n + 1) | z ∈ C ∧
        Q.center (Fin.init z) - P.center (Fin.init z) = 0},
      {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ 0 < Q.center p - P.center p}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0},
      {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p < 0}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0},
      C \ ({z : Space (n + 1) | z ∈ C ∧
        Q.center (Fin.init z) - P.center (Fin.init z) = 0} ∪
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              0 < Q.center p - P.center p}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0} ∪
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              Q.center p - P.center p < 0}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0})],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · show GloballySubanalytic {z : Space (n + 1) | z ∈ C ∧
        Q.center (Fin.init z) - P.center (Fin.init z) = 0}
      exact hS0
    · show GloballySubanalytic {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ 0 < Q.center p - P.center p}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0}
      exact hTplus
    · show GloballySubanalytic {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p < 0}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0}
      exact hTminus
    · show GloballySubanalytic (C \
        ({z : Space (n + 1) | z ∈ C ∧
          Q.center (Fin.init z) - P.center (Fin.init z) = 0} ∪
          {z : Space (n + 1) | z ∈
            {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
              {p : Space n | p ∈ parameterBase C ∧
                0 < Q.center p - P.center p}} ∧
            z (Fin.last n) - P.center (Fin.init z) = 0} ∪
          {z : Space (n + 1) | z ∈
            {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
              {p : Space n | p ∈ parameterBase C ∧
                Q.center p - P.center p < 0}} ∧
            z (Fin.last n) - P.center (Fin.init z) = 0}))
      rw [Set.sdiff_eq]
      exact hC.inter ((hS0.union hTplus).union hTminus).compl
  · intro i
    fin_cases i
    · show {z : Space (n + 1) | z ∈ C ∧
        Q.center (Fin.init z) - P.center (Fin.init z) = 0} ⊆ C
      exact fun _ hz => hz.1
    · show {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ 0 < Q.center p - P.center p}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0} ⊆ C
      exact fun _ hz => (hz.1).1
    · show {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p < 0}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0} ⊆ C
      exact fun _ hz => (hz.1).1
    · show C \
        ({z : Space (n + 1) | z ∈ C ∧
          Q.center (Fin.init z) - P.center (Fin.init z) = 0} ∪
          {z : Space (n + 1) | z ∈
            {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
              {p : Space n | p ∈ parameterBase C ∧
                0 < Q.center p - P.center p}} ∧
            z (Fin.last n) - P.center (Fin.init z) = 0} ∪
          {z : Space (n + 1) | z ∈
            {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
              {p : Space n | p ∈ parameterBase C ∧
                Q.center p - P.center p < 0}} ∧
            z (Fin.last n) - P.center (Fin.init z) = 0}) ⊆ C
      exact fun _ hz => hz.1
  · intro i j hij
    fin_cases i <;> fin_cases j
    · simp at hij
    · show Disjoint
        {z : Space (n + 1) | z ∈ C ∧
          Q.center (Fin.init z) - P.center (Fin.init z) = 0}
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              0 < Q.center p - P.center p}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      have hpos : 0 < Q.center (Fin.init x) - P.center (Fin.init x) :=
        hx'.1.2.2
      rw [hx.2] at hpos
      exact lt_irrefl _ hpos
    · show Disjoint
        {z : Space (n + 1) | z ∈ C ∧
          Q.center (Fin.init z) - P.center (Fin.init z) = 0}
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              Q.center p - P.center p < 0}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      have hneg : Q.center (Fin.init x) - P.center (Fin.init x) < 0 :=
        hx'.1.2.2
      rw [hx.2] at hneg
      exact lt_irrefl _ hneg
    · show Disjoint
        {z : Space (n + 1) | z ∈ C ∧
          Q.center (Fin.init z) - P.center (Fin.init z) = 0}
        (C \
          ({z : Space (n + 1) | z ∈ C ∧
            Q.center (Fin.init z) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  0 < Q.center p - P.center p}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  Q.center p - P.center p < 0}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0}))
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx'.2 (Or.inl (Or.inl hx))
    · show Disjoint
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              0 < Q.center p - P.center p}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
        {z : Space (n + 1) | z ∈ C ∧
          Q.center (Fin.init z) - P.center (Fin.init z) = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      have hpos : 0 < Q.center (Fin.init x) - P.center (Fin.init x) :=
        hx.1.2.2
      rw [hx'.2] at hpos
      exact lt_irrefl _ hpos
    · simp at hij
    · show Disjoint
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              0 < Q.center p - P.center p}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              Q.center p - P.center p < 0}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      have hpos : 0 < Q.center (Fin.init x) - P.center (Fin.init x) :=
        hx.1.2.2
      have hneg : Q.center (Fin.init x) - P.center (Fin.init x) < 0 :=
        hx'.1.2.2
      exact absurd hneg (not_lt.mpr hpos.le)
    · show Disjoint
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              0 < Q.center p - P.center p}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
        (C \
          ({z : Space (n + 1) | z ∈ C ∧
            Q.center (Fin.init z) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  0 < Q.center p - P.center p}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  Q.center p - P.center p < 0}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0}))
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx'.2 (Or.inl (Or.inr hx))
    · show Disjoint
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              Q.center p - P.center p < 0}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
        {z : Space (n + 1) | z ∈ C ∧
          Q.center (Fin.init z) - P.center (Fin.init z) = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      have hneg : Q.center (Fin.init x) - P.center (Fin.init x) < 0 :=
        hx.1.2.2
      rw [hx'.2] at hneg
      exact lt_irrefl _ hneg
    · show Disjoint
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              Q.center p - P.center p < 0}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              0 < Q.center p - P.center p}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      have hneg : Q.center (Fin.init x) - P.center (Fin.init x) < 0 :=
        hx.1.2.2
      have hpos : 0 < Q.center (Fin.init x) - P.center (Fin.init x) :=
        hx'.1.2.2
      exact absurd hpos (not_lt.mpr hneg.le)
    · simp at hij
    · show Disjoint
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              Q.center p - P.center p < 0}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
        (C \
          ({z : Space (n + 1) | z ∈ C ∧
            Q.center (Fin.init z) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  0 < Q.center p - P.center p}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  Q.center p - P.center p < 0}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0}))
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx'.2 (Or.inr hx)
    · show Disjoint
        (C \
          ({z : Space (n + 1) | z ∈ C ∧
            Q.center (Fin.init z) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  0 < Q.center p - P.center p}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  Q.center p - P.center p < 0}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0}))
        {z : Space (n + 1) | z ∈ C ∧
          Q.center (Fin.init z) - P.center (Fin.init z) = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx.2 (Or.inl (Or.inl hx'))
    · show Disjoint
        (C \
          ({z : Space (n + 1) | z ∈ C ∧
            Q.center (Fin.init z) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  0 < Q.center p - P.center p}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  Q.center p - P.center p < 0}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0}))
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              0 < Q.center p - P.center p}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx.2 (Or.inl (Or.inr hx'))
    · show Disjoint
        (C \
          ({z : Space (n + 1) | z ∈ C ∧
            Q.center (Fin.init z) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  0 < Q.center p - P.center p}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0} ∪
            {z : Space (n + 1) | z ∈
              {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
                {p : Space n | p ∈ parameterBase C ∧
                  Q.center p - P.center p < 0}} ∧
              z (Fin.last n) - P.center (Fin.init z) = 0}))
        {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              Q.center p - P.center p < 0}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0}
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hx.2 (Or.inr hx')
    · simp at hij
  · intro z hzC
    have hbase_mem : Fin.init z ∈ parameterBase C :=
      ⟨z (Fin.last n), by simpa only [Fin.snoc_init_self] using hzC⟩
    rcases lt_trichotomy (Q.center (Fin.init z) - P.center (Fin.init z)) 0
      with hlt | heq | hgt
    · by_cases ht : z (Fin.last n) - P.center (Fin.init z) = 0
      · exact ⟨2, ⟨⟨hzC, hbase_mem, hlt⟩, ht⟩⟩
      · exact ⟨3, hzC, fun hcon => hcon.elim
          (fun h01 => h01.elim
            (fun h0 => absurd h0.2 (ne_of_lt hlt))
            (fun h1 => ht h1.2))
          (fun h2 => ht h2.2)⟩
    · exact ⟨0, ⟨hzC, heq⟩⟩
    · by_cases ht : z (Fin.last n) - P.center (Fin.init z) = 0
      · exact ⟨1, ⟨⟨hzC, hbase_mem, hgt⟩, ht⟩⟩
      · exact ⟨3, hzC, fun hcon => hcon.elim
          (fun h01 => h01.elim
            (fun h0 => absurd h0.2 (ne_of_gt hgt))
            (fun h1 => ht h1.2))
          (fun h2 => ht h2.2)⟩
  · exact exists_recenter_on_agreeing_centers P Q hC
  · have hTplus : GloballySubanalytic {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ 0 < Q.center p - P.center p}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0} := hTplus
    have hsub : {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ 0 < Q.center p - P.center p}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0} ⊆ C :=
      fun _ hz => (hz.1).1
    have hsep : ∀ p ∈ parameterBase {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ 0 < Q.center p - P.center p}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0},
        0 < 1 * (Q.center p - P.center p) := by
      rintro p ⟨t, ht⟩
      obtain ⟨hS, -⟩ := ht
      obtain ⟨hzC, hP⟩ := hS
      rw [Fin.init_snoc] at hP
      obtain ⟨hbm, hpos⟩ := hP
      simpa only [one_mul] using hpos
    have hthin : ∀ z ∈ {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ 0 < Q.center p - P.center p}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0},
        z (Fin.last n) - P.center (Fin.init z) = 0 :=
      fun _ hz => hz.2
    exact exists_far_recenter_on_thin_locus P Q hTplus hsub (1 : ℝ)
      (Or.inl rfl) hsep hthin
  · have hTminus : GloballySubanalytic {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p < 0}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0} := hTminus
    have hsub : {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p < 0}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0} ⊆ C :=
      fun _ hz => (hz.1).1
    have hsep : ∀ p ∈ parameterBase {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p < 0}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0},
        0 < -1 * (Q.center p - P.center p) := by
      rintro p ⟨t, ht⟩
      obtain ⟨hS, -⟩ := ht
      obtain ⟨hzC, hP⟩ := hS
      rw [Fin.init_snoc] at hP
      obtain ⟨hbm, hneg⟩ := hP
      rw [neg_one_mul]
      exact neg_pos.mpr hneg
    have hthin : ∀ z ∈ {z : Space (n + 1) | z ∈
        {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p < 0}} ∧
        z (Fin.last n) - P.center (Fin.init z) = 0},
        z (Fin.last n) - P.center (Fin.init z) = 0 :=
      fun _ hz => hz.2
    exact exists_far_recenter_on_thin_locus P Q hTminus hsub (-1 : ℝ)
      (Or.inr rfl) hsep hthin
  · constructor
    · intro z hz
      have hns0 : z ∉ {z : Space (n + 1) | z ∈ C ∧
          Q.center (Fin.init z) - P.center (Fin.init z) = 0} :=
        fun h => hz.2 (Or.inl (Or.inl h))
      have hntp : z ∉ {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              0 < Q.center p - P.center p}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0} :=
        fun h => hz.2 (Or.inl (Or.inr h))
      have hntm : z ∉ {z : Space (n + 1) | z ∈
          {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧
              Q.center p - P.center p < 0}} ∧
          z (Fin.last n) - P.center (Fin.init z) = 0} :=
        fun h => hz.2 (Or.inr h)
      by_cases hSp : z ∈ {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
          {p : Space n | p ∈ parameterBase C ∧ 0 < Q.center p - P.center p}}
      · exact fun h => hntp ⟨hSp, h⟩
      · have hbase_mem : Fin.init z ∈ parameterBase C :=
          ⟨z (Fin.last n), by simpa only [Fin.snoc_init_self] using hz.1⟩
        have hSm : z ∈ {z : Space (n + 1) | z ∈ C ∧ Fin.init z ∈
            {p : Space n | p ∈ parameterBase C ∧ Q.center p - P.center p < 0}} := by
          rcases lt_trichotomy (Q.center (Fin.init z) - P.center (Fin.init z)) 0
            with h | h | h
          · exact ⟨hz.1, hbase_mem, h⟩
          · exact absurd ⟨hz.1, h⟩ hns0
          · exact absurd ⟨hz.1, hbase_mem, h⟩ hSp
        exact fun h => hntm ⟨hSm, h⟩
    · intro z hz
      have hns0 : z ∉ {z : Space (n + 1) | z ∈ C ∧
          Q.center (Fin.init z) - P.center (Fin.init z) = 0} :=
        fun h => hz.2 (Or.inl (Or.inl h))
      exact fun h => hns0 ⟨hz.1, h⟩

end Hilbert16.Preparation
