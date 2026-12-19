import Target
import TriangleMax
import TriangleMoments

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro degree baseLength hdegree hbase
  exact TriangleContent.fixedTriangle_max_list degree baseLength hdegree hbase
    (TriangleContent.triangleMomentPolynomial baseLength)
    (TriangleContent.fixedTriangle_bounded hbase.ne')
    (TriangleContent.fixedTriangle_volume_le hbase.ne')
    (TriangleContent.triangleMomentPolynomial_eval hbase.ne')
