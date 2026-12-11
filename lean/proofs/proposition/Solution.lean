-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.ConceptDynamics.GraphColoring.JacoProgression

open D5.S3.ConceptDynamics.GraphColoring
open D5.S0.Certificates.JacoExponentialDominationRefutation (extendEndpoints endpointTable)

private def targetEndpoints : ℕ → Array ℕ :=
  Nat.rec ((Array.empty : Array ℕ).push 0) fun n table =>
    let label := n + 1
    let indegree := ((Finset.range label).filter fun i => 1 ≤ i ∧ label ≤ table[i]!).card
    table.push (2 * label - indegree)

private theorem targetEndpoints_eq :
    targetEndpoints = endpointTable := by
  funext n
  induction n with
  | zero => first | rfl | decide
  | succ n ih =>
    change extendEndpoints (targetEndpoints n) (n + 1) = endpointTable (n + 1)
    simpa only [endpointTable] using congrArg (fun table => extendEndpoints table (n + 1)) ih

private def graphFromEndpoints (endpoints : ℕ → Array ℕ) (n : ℕ) :
    SimpleGraph ↑(Finset.Icc 1 n) :=
  let rightEndpoint (i : ℕ) := (endpoints i).back!
  let adjacent (i j : ℕ) : Prop :=
    (i < j ∧ j ≤ rightEndpoint i) ∨ (j < i ∧ i ≤ rightEndpoint j)
  { Adj := fun a b => adjacent a.1 b.1
    symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
    loopless := ⟨fun _ h =>
      h.elim (fun h => Nat.lt_irrefl _ h.1) (fun h => Nat.lt_irrefl _ h.1)⟩ }

private noncomputable def maximumDegreeFromEndpoints (endpoints : ℕ → Array ℕ) (n : ℕ) : ℕ :=
  letI : DecidableRel (graphFromEndpoints endpoints n).Adj := by
    intro a b
    change Decidable
      ((a.1 < b.1 ∧ b.1 ≤ (endpoints a.1).back!) ∨
        (b.1 < a.1 ∧ a.1 ≤ (endpoints b.1).back!))
    infer_instance
  (graphFromEndpoints endpoints n).maxDegree

private theorem kokProgressionStarts :
    JacoProgression.blockStart 1 = 9 ∧ JacoProgression.blockStart 2 = 20 ∧
      JacoProgression.blockStart 3 = 31 := by
  have hlo : (8 : ℝ) / 5 < Real.goldenRatio := by
    rw [Real.goldenRatio]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have hhi : Real.goldenRatio < (13 : ℝ) / 8 := by
    rw [Real.goldenRatio]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have hf4 : ⌊4 * Real.goldenRatio⌋₊ = 6 := by
    apply (Nat.floor_eq_iff
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) Real.goldenRatio_pos.le)).mpr
    constructor <;> push_cast <;> linarith
  have hf9 : ⌊9 * Real.goldenRatio⌋₊ = 14 := by
    apply (Nat.floor_eq_iff
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) Real.goldenRatio_pos.le)).mpr
    constructor <;> push_cast <;> linarith
  have hf14 : ⌊14 * Real.goldenRatio⌋₊ = 22 := by
    apply (Nat.floor_eq_iff
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14) Real.goldenRatio_pos.le)).mpr
    constructor <;> push_cast <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · change ⌊4 * Real.goldenRatio⌋₊ + 3 = 9
    rw [hf4]
  · change ⌊9 * Real.goldenRatio⌋₊ + 6 = 20
    rw [hf9]
  · change ⌊14 * Real.goldenRatio⌋₊ + 9 = 31
    rw [hf14]

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨_, _, _, _, _, hpartition, _, hnonempty, hdegree⟩ := JacoProgression.result
  obtain ⟨h1, h2, h3⟩ := kokProgressionStarts
  let start (q : ℕ) := if q = 0 then 1 else 5 * JacoProgression.blockStart q
  have memBlock (q n : ℕ) :
      n ∈ JacoProgression.block q ↔ start q ≤ n ∧ n < start (q + 1) := by
    have hpos : 1 ≤ JacoProgression.blockStart (q + 1) := by
      simp only [JacoProgression.blockStart, Nat.succ_ne_zero, ↓reduceIte]
      omega
    have hnext : start (q + 1) = 5 * JacoProgression.blockStart (q + 1) := by
      simp only [start, Nat.succ_ne_zero, ↓reduceIte]
    rw [JacoProgression.block, Finset.mem_Icc, hnext]
    change (start q ≤ n ∧ n ≤ 5 * JacoProgression.blockStart (q + 1) - 1) ↔
      (start q ≤ n ∧ n < 5 * JacoProgression.blockStart (q + 1))
    omega
  refine ⟨start, 154, rfl, ?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · norm_num [start, h1]
  · norm_num [start, h2]
  · norm_num [start, h3]
  · intro q
    obtain ⟨n, hn⟩ := hnonempty q
    obtain ⟨hlo, hhi⟩ := (memBlock q n).mp hn
    exact lt_of_le_of_lt hlo hhi
  · intro n hn
    simpa only [memBlock] using hpartition n hn
  · intro q k _ hlo hhi
    have h := hdegree q k ((memBlock q (5 * k)).mpr ⟨hlo, hhi⟩)
    change ((JacoDomPathDiameterRefutation.jaco (5 * k)).maxDegree : ℤ) =
      3 * (k : ℤ) + (q : ℤ) at h
    have hnat : (JacoDomPathDiameterRefutation.jaco (5 * k)).maxDegree = 3 * k + q := by
      exact_mod_cast h
    change maximumDegreeFromEndpoints targetEndpoints (5 * k) = 3 * k + q
    rw [targetEndpoints_eq]
    first
    | exact hnat
    | unfold maximumDegreeFromEndpoints
      try dsimp only
      convert hnat using 2 <;> apply Subsingleton.elim
