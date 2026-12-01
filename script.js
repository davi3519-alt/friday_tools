"use strict";

const qrInput = document.querySelector("#qr-input");
const qrCanvas = document.querySelector("#qr-canvas");
const qrDownload = document.querySelector("#qr-download");
const qrStatus = document.querySelector("#qr-status");
const qrContext = qrCanvas.getContext("2d");
const qrCanvasSize = qrCanvas.width;

const photoInput = document.querySelector("#photo-input");
const photoCanvas = document.querySelector("#photo-canvas");
const photoContext = photoCanvas.getContext("2d");
const photoDownload = document.querySelector("#photo-download");
const photoStatus = document.querySelector("#photo-status");
const photoEmpty = document.querySelector("#photo-empty");
const zoomSlider = document.querySelector("#zoom-slider");
const zoomValue = document.querySelector("#zoom-value");
const verticalSlider = document.querySelector("#vertical-slider");
const verticalValue = document.querySelector("#vertical-value");

const pdfCompressFileInput = document.querySelector("#pdf-compress-file");
const pdfQualitySlider = document.querySelector("#pdf-quality");
const pdfQualityValue = document.querySelector("#pdf-quality-value");
const pdfCompressStart = document.querySelector("#pdf-compress-start");
const pdfCompressStatus = document.querySelector("#pdf-compress-status");
const pdfCompressResult = document.querySelector("#pdf-compress-result");
const pdfCompressDownload = document.querySelector("#pdf-compress-download");
const pdfOriginalSize = document.querySelector("#pdf-original-size");
const pdfCompressedSize = document.querySelector("#pdf-compressed-size");
const pdfSaving = document.querySelector("#pdf-saving");

const pdfMergeFileInput = document.querySelector("#pdf-merge-files-input");
const pdfMergeList = document.querySelector("#pdf-merge-list");
const pdfMergeEmpty = document.querySelector("#pdf-merge-empty");
const pdfMergeCount = document.querySelector("#pdf-merge-count");
const pdfMergeStart = document.querySelector("#pdf-merge-start");
const pdfMergeStatus = document.querySelector("#pdf-merge-status");
const pdfMergeResult = document.querySelector("#pdf-merge-result");
const pdfMergeSummary = document.querySelector("#pdf-merge-summary");
const pdfMergeDownload = document.querySelector("#pdf-merge-download");

const pdfSplitFileInput = document.querySelector("#pdf-split-file");
const pdfSplitInfo = document.querySelector("#pdf-split-info");
const pdfSplitRangeInput = document.querySelector("#pdf-split-range");
const pdfSplitStart = document.querySelector("#pdf-split-start");
const pdfSplitStatus = document.querySelector("#pdf-split-status");
const pdfSplitResult = document.querySelector("#pdf-split-result");
const pdfSplitSummary = document.querySelector("#pdf-split-summary");
const pdfSplitDownload = document.querySelector("#pdf-split-download");

let sourcePhoto = null;
let photoObjectUrl = null;
let selectedCompressionFile = null;
let compressedPdfBlob = null;
let selectedMergeFiles = [];
let mergedPdfBlob = null;
let selectedSplitBytes = null;
let splitTotalPages = 0;
let splitPdfBlob = null;
let splitOutputFilename = "split.pdf";

const pdfWorkerUrl = "https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/pdf.worker.min.js";
if (window.pdfjsLib) {
  window.pdfjsLib.GlobalWorkerOptions.workerSrc = pdfWorkerUrl;
}

function setStatus(element, message, isError) {
  if (!element) return;
  element.textContent = message;
  element.classList.toggle("is-error", Boolean(isError));
}

function addBits(bits, value, length) {
  for (let bit = length - 1; bit >= 0; bit -= 1) {
    bits.push((value >>> bit) & 1);
  }
}

function multiplyInQrField(left, right) {
  let product = 0;
  while (right > 0) {
    if (right & 1) product ^= left;
    left <<= 1;
    if (left & 0x100) left ^= 0x11D;
    right >>>= 1;
  }
  return product;
}

function makeErrorCorrectionDivisor(degree) {
  const result = Array(degree).fill(0);
  result[degree - 1] = 1;
  let root = 1;
  for (let i = 0; i < degree; i += 1) {
    for (let j = 0; j < degree; j += 1) {
      result[j] = multiplyInQrField(result[j], root);
      if (j + 1 < degree) result[j] ^= result[j + 1];
    }
    root = multiplyInQrField(root, 2);
  }
  return result;
}

function makeErrorCorrectionRemainder(data, divisor) {
  const result = Array(divisor.length).fill(0);
  for (const byte of data) {
    const factor = byte ^ result[0];
    result.shift();
    result.push(0);
    for (let i = 0; i < result.length; i += 1) {
      result[i] ^= multiplyInQrField(divisor[i], factor);
    }
  }
  return result;
}

function makeOfflineQrMatrix(text) {
  const data = Array.from
