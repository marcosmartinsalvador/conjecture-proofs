import conjectures.oberwolfach_three.Cover
import conjectures.oberwolfach_three.Seeds0
import conjectures.oberwolfach_three.Seeds1
import conjectures.oberwolfach_three.Seeds2
import conjectures.oberwolfach_three.Seeds3

namespace Ober
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem base125_3 : Row 125 3 3 := by
  refine rowCons (realize seed1422 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3053 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3054 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3055 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3056 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1428 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3057 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1422 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1430 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1431 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1432 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1433 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1428 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1434 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1422 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_4 : Row 125 4 4 := by
  refine rowCons (realize seed3058 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3059 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3060 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1441 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3061 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1444 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1445 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1446 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1447 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1441 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1448 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1444 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_5 : Row 125 5 5 := by
  refine rowCons (realize seed1451 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1452 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1454 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1455 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1458 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1451 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1452 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1454 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1455 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_6 : Row 125 6 6 := by
  refine rowCons (realize seed1463 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3062 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1465 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1467 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1468 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1469 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1470 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1463 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1471 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1465 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1467 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1468 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_7 : Row 125 7 7 := by
  refine rowCons (realize seed1476 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1477 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1479 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1480 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1481 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1482 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1483 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1476 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1477 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1479 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1480 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_8 : Row 125 8 8 := by
  refine rowCons (realize seed1488 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1489 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1491 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1492 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1493 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1494 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1495 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1496 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1489 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1491 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_9 : Row 125 9 9 := by
  refine rowCons (realize seed1502 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1504 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1505 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1506 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1507 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1508 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1509 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1502 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1510 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_10 : Row 125 10 10 := by
  refine rowCons (realize seed1517 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1519 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1520 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1521 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1522 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1523 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1524 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1517 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_11 : Row 125 11 11 := by
  refine rowCons (realize seed1422 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1530 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1531 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1532 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1533 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1427 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1534 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1535 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1422 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_12 : Row 125 12 12 := by
  refine rowCons (realize seed1541 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1542 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1439 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1543 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1544 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1545 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1443 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1546 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_13 : Row 125 13 13 := by
  refine rowCons (realize seed1451 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1555 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1453 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1556 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1557 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1456 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1457 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_14 : Row 125 14 14 := by
  refine rowCons (realize seed1463 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1568 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1569 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1466 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1570 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1571 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_15 : Row 125 15 15 := by
  refine rowCons (realize seed1476 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1579 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1478 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1580 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1581 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_16 : Row 125 16 16 := by
  refine rowCons (realize seed1496 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1590 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1490 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1491 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_17 : Row 125 17 17 := by
  refine rowCons (realize seed1502 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1503 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1598 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_18 : Row 125 18 18 := by
  refine rowCons (realize seed1603 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1518 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base125_19 : Row 125 19 19 := by
  refine rowCons (realize seed1422 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri125 : Tri 125 3 := by
  refine triCons base125_3 ?_
  refine triCons base125_4 ?_
  refine triCons base125_5 ?_
  refine triCons base125_6 ?_
  refine triCons base125_7 ?_
  refine triCons base125_8 ?_
  refine triCons base125_9 ?_
  refine triCons base125_10 ?_
  refine triCons base125_11 ?_
  refine triCons base125_12 ?_
  refine triCons base125_13 ?_
  refine triCons base125_14 ?_
  refine triCons base125_15 ?_
  refine triCons base125_16 ?_
  refine triCons base125_17 ?_
  refine triCons base125_18 ?_
  refine triCons base125_19 ?_
  exact endTri (by decide)

theorem base126_3 : Row 126 3 3 := by
  refine rowCons (realize seed1623 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1625 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1627 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1628 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1629 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1623 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1625 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1627 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1628 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1629 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1623 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_4 : Row 126 4 4 := by
  refine rowCons (realize seed1637 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1640 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1641 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1642 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1643 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1644 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1645 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1640 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1641 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1642 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1643 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1644 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_5 : Row 126 5 5 := by
  refine rowCons (realize seed1651 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1654 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1656 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1657 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1658 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1651 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1654 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1656 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1657 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_6 : Row 126 6 6 := by
  refine rowCons (realize seed1665 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1667 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1668 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1669 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1670 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1671 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1672 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1665 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1667 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1668 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1669 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1670 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_7 : Row 126 7 7 := by
  refine rowCons (realize seed1677 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1682 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1683 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1684 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1677 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_8 : Row 126 8 8 := by
  refine rowCons (realize seed1692 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1693 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1695 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1696 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1697 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1698 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1699 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1692 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1693 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1695 4 ⟨4,0,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_9 : Row 126 9 9 := by
  refine rowCons (realize seed1707 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1708 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1710 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1711 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1712 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1713 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1714 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1707 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1708 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_10 : Row 126 10 10 := by
  refine rowCons (realize seed1721 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1722 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1723 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1724 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1725 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1726 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1727 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1728 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1721 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_11 : Row 126 11 11 := by
  refine rowCons (realize seed1623 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1624 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1735 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1626 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1736 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1737 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1738 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1630 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1623 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_12 : Row 126 12 12 := by
  refine rowCons (realize seed1645 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1638 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1639 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1747 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1748 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1749 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1750 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1644 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_13 : Row 126 13 13 := by
  refine rowCons (realize seed1651 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1652 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1653 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1760 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1655 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1761 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1762 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_14 : Row 126 14 14 := by
  refine rowCons (realize seed1665 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1666 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1772 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1773 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1774 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1775 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_15 : Row 126 15 15 := by
  refine rowCons (realize seed1677 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1678 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1679 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1680 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1681 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_16 : Row 126 16 16 := by
  refine rowCons (realize seed1692 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1788 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1694 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1695 4 ⟨3,1,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_17 : Row 126 17 17 := by
  refine rowCons (realize seed1707 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1793 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1709 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_18 : Row 126 18 18 := by
  refine rowCons (realize seed1799 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1729 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base126_19 : Row 126 19 19 := by
  refine rowCons (realize seed1623 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri126 : Tri 126 3 := by
  refine triCons base126_3 ?_
  refine triCons base126_4 ?_
  refine triCons base126_5 ?_
  refine triCons base126_6 ?_
  refine triCons base126_7 ?_
  refine triCons base126_8 ?_
  refine triCons base126_9 ?_
  refine triCons base126_10 ?_
  refine triCons base126_11 ?_
  refine triCons base126_12 ?_
  refine triCons base126_13 ?_
  refine triCons base126_14 ?_
  refine triCons base126_15 ?_
  refine triCons base126_16 ?_
  refine triCons base126_17 ?_
  refine triCons base126_18 ?_
  refine triCons base126_19 ?_
  exact endTri (by decide)

theorem base127_3 : Row 127 3 3 := by
  refine rowCons (realize seed3063 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3064 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1812 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3065 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1814 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1815 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1816 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1817 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1818 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1812 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1814 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1815 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1816 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1817 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_4 : Row 127 4 4 := by
  refine rowCons (realize seed3066 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3067 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3068 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1826 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1828 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1829 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1830 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1831 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1832 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1826 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1828 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1829 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_5 : Row 127 5 5 := by
  refine rowCons (realize seed3069 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed3070 4 ⟨2,2,2,2,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1841 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1843 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1844 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1845 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1846 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1847 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1841 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1843 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1844 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_6 : Row 127 6 6 := by
  refine rowCons (realize seed1853 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1858 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1859 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1860 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1853 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1858 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_7 : Row 127 7 7 := by
  refine rowCons (realize seed1868 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1872 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1873 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1874 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1875 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1868 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1872 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_8 : Row 127 8 8 := by
  refine rowCons (realize seed1882 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1884 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1886 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1887 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1888 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1889 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1882 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1884 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_9 : Row 127 9 9 := by
  refine rowCons (realize seed1897 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1898 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1899 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1900 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1901 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1902 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1903 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1904 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1897 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1905 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1899 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_10 : Row 127 10 10 := by
  refine rowCons (realize seed1914 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1915 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1916 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1917 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1918 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1919 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1920 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1921 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1922 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1915 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_11 : Row 127 11 11 := by
  refine rowCons (realize seed1927 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1928 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1811 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1929 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1819 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1930 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1931 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1932 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1927 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_12 : Row 127 12 12 := by
  refine rowCons (realize seed1830 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1823 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1941 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1942 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1943 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1827 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1944 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1945 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_13 : Row 127 13 13 := by
  refine rowCons (realize seed1846 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1951 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1840 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1952 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1842 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1953 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1844 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_14 : Row 127 14 14 := by
  refine rowCons (realize seed1853 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1854 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1855 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1856 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1857 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1858 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_15 : Row 127 15 15 := by
  refine rowCons (realize seed1868 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1869 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1870 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1871 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1972 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_16 : Row 127 16 16 := by
  refine rowCons (realize seed1882 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1883 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1982 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1885 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_17 : Row 127 17 17 := by
  refine rowCons (realize seed1897 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1988 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1989 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_18 : Row 127 18 18 := by
  refine rowCons (realize seed1922 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed1994 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base127_19 : Row 127 19 19 := by
  refine rowCons (realize seed1927 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri127 : Tri 127 3 := by
  refine triCons base127_3 ?_
  refine triCons base127_4 ?_
  refine triCons base127_5 ?_
  refine triCons base127_6 ?_
  refine triCons base127_7 ?_
  refine triCons base127_8 ?_
  refine triCons base127_9 ?_
  refine triCons base127_10 ?_
  refine triCons base127_11 ?_
  refine triCons base127_12 ?_
  refine triCons base127_13 ?_
  refine triCons base127_14 ?_
  refine triCons base127_15 ?_
  refine triCons base127_16 ?_
  refine triCons base127_17 ?_
  refine triCons base127_18 ?_
  refine triCons base127_19 ?_
  exact endTri (by decide)

theorem base128_3 : Row 128 3 3 := by
  refine rowCons (realize seed2011 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2013 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2015 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2016 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2017 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2018 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2019 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2013 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2015 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2016 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2017 4 ⟨3,1,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2018 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2019 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_4 : Row 128 4 4 := by
  refine rowCons (realize seed2026 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2029 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2031 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2033 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2026 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2029 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2031 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2033 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_5 : Row 128 5 5 := by
  refine rowCons (realize seed2042 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2046 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2047 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2048 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2049 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2042 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2046 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2047 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2048 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_6 : Row 128 6 6 := by
  refine rowCons (realize seed2054 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2057 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2059 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2060 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2061 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2054 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2057 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2059 4 ⟨0,4,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_7 : Row 128 7 7 := by
  refine rowCons (realize seed2069 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2073 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2074 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2075 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2076 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2069 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 4 ⟨0,4,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2073 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_8 : Row 128 8 8 := by
  refine rowCons (realize seed2085 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2089 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2090 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2091 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2092 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2085 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_9 : Row 128 9 9 := by
  refine rowCons (realize seed2102 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2104 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2105 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2106 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2107 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2108 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2109 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2102 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2104 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_10 : Row 128 10 10 := by
  refine rowCons (realize seed2117 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2118 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2119 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2120 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2121 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2122 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2123 4 ⟨4,0,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2124 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2117 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2118 4 ⟨1,3,0,4,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_11 : Row 128 11 11 := by
  refine rowCons (realize seed2130 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2012 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2131 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2014 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2132 4 ⟨0,4,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2133 4 ⟨3,1,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2134 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2135 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2130 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_12 : Row 128 12 12 := by
  refine rowCons (realize seed2146 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2027 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2028 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2147 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2030 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2148 4 ⟨4,0,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2032 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2149 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_13 : Row 128 13 13 := by
  refine rowCons (realize seed2042 4 ⟨3,1,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2043 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2044 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2045 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2155 4 ⟨0,4,0,4,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2156 4 ⟨1,3,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2157 4 ⟨0,4,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_14 : Row 128 14 14 := by
  refine rowCons (realize seed2054 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2055 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2056 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2166 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2058 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2059 4 ⟨1,3,2,2,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_15 : Row 128 15 15 := by
  refine rowCons (realize seed2069 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2070 4 ⟨1,3,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2071 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2072 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2176 4 ⟨4,0,4,0,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_16 : Row 128 16 16 := by
  refine rowCons (realize seed2085 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2086 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2087 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2088 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_17 : Row 128 17 17 := by
  refine rowCons (realize seed2102 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2103 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2183 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_18 : Row 128 18 18 := by
  refine rowCons (realize seed2117 4 ⟨3,1,3,1,0⟩ (by decide +kernel)) ?_
  refine rowCons (realize seed2191 4 ⟨4,0,3,1,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem base128_19 : Row 128 19 19 := by
  refine rowCons (realize seed2130 4 ⟨1,3,1,3,0⟩ (by decide +kernel)) ?_
  exact endRow (by decide)

theorem tri128 : Tri 128 3 := by
  refine triCons base128_3 ?_
  refine triCons base128_4 ?_
  refine triCons base128_5 ?_
  refine triCons base128_6 ?_
  refine triCons base128_7 ?_
  refine triCons base128_8 ?_
  refine triCons base128_9 ?_
  refine triCons base128_10 ?_
  refine triCons base128_11 ?_
  refine triCons base128_12 ?_
  refine triCons base128_13 ?_
  refine triCons base128_14 ?_
  refine triCons base128_15 ?_
  refine triCons base128_16 ?_
  refine triCons base128_17 ?_
  refine triCons base128_18 ?_
  refine triCons base128_19 ?_
  exact endTri (by decide)

end Ober
